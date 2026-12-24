module

public import DCH.Hull.ChartBucketRisePatchFitArchive
import Mathlib.Tactic

/-! Relate each directory's low cutoff and sidecar to the physical fleet. These facts localize to protected subheaps. -/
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

def FleetHeaders (c : Config) (m : Fleet) (h : Rows 6) :=
  ∀i,c.active i → ∀v,h.lookup (c.page i)=some v → v 1=.ptr (m (c.page i)).header

theorem fleet_headers
    (joint : Joint c.registry c.extra c.pages c.page c.point own db.links m)
    (keep : Preserves h own) : FleetHeaders c m h := by
  intro i active v rd
  obtain ⟨_,lk,ptr,_⟩ := (joint.fleet.slots _ (joint.allocated _ active)).ports
  obtain rfl := Option.some.inj (lk.symm.trans (keep _ _ rd))
  exact ptr

theorem Display.low
    (shown : Display c m h fb n tX w) (read : FleetHeaders c m h) :
    Carry.Low (Arena.project h) (Locate.addr c n (tree c n tX))
      (physicalSlots c h n (tree c n tX)) := by
  cases n with
  | zero =>
    rw [Display] at shown
    obtain ⟨a,b,_,one,two,three,_⟩ :=
      (shown.2.tip (Locate.addr c 0) (physicalSlots c h 0) rfl rfl).get
    exact ⟨a,b,one,two,three⟩
  | succ n =>
    rw [Display] at shown
    obtain ⟨⟨active,v,rd,_⟩,⟨side,_,dir⟩,_⟩ := shown
    obtain ⟨_,_,_,_,hit,_⟩ := dir.historical
    exact ⟨_,side,⟨_,LeafPage.data rd,read _ active _ rd⟩,dir.edge,⟨_,hit,rfl⟩⟩

theorem Display.present
    (shown : Display c m h fb n tX w) :
    c.active (Sentinels.Symbolic.self n tX).addr ∧
    ∃v,h.lookup (c.page (Sentinels.Symbolic.self n tX).addr)=some v := by
  cases n with
  | zero =>
    rw [Display] at shown
    obtain ⟨_,rd,_⟩ := shown.2.page
    exact ⟨shown.2.live,_,rd⟩
  | succ n =>
    rw [Display] at shown
    obtain ⟨_,rd,_⟩ := shown.1.2
    exact ⟨shown.1.1,_,rd⟩

theorem Display.relabel
    (shown : Display c m h fb n tX w) (read : FleetHeaders c m h)
    (grow_ : Growth c post i) (keep : Preserves h k) :
    Locate.addr post n (tree c n tX)=Locate.addr c n (tree c n tX) ∧
    physicalSlots c h n (tree c n tX)=physicalSlots post k n (tree c n tX) := by
  have addr : Locate.addr post n (tree c n tX)=Locate.addr c n (tree c n tX) := by
    simp only [Locate.addr,tree,self_named,Site.named]
    exact grow_.address _ shown.present.1
  obtain ⟨a,b,one,two,three⟩ := shown.low read
  have pass := NavigationSpliceRepack.projected keep
  refine ⟨addr,Eq.symm (Carry.low_eq ?_)⟩
  rw [addr]
  exact ⟨a,b,one.mono pass,two.mono pass,three.mono pass⟩

theorem Display.header
    (shown : Display c m h fb n tX w) (old : FleetHeaders c m h)
    (new_ : FleetHeaders post b k) (grow_ : Growth c post i) (keep : Preserves h k) :
    let j := (Sentinels.Symbolic.self n tX).addr
    (b (post.page j)).header=(m (c.page j)).header := by
  obtain ⟨active,_,rd⟩ := shown.present
  have lk := keep _ _ rd
  rw [←grow_.address _ active] at lk
  exact Word.ptr.inj ((new_ _ ((grow_.active _).mpr (Or.inr active)) _ lk).symm.trans (old _ active _ rd))

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
