module

public import DCH.Hull.ChartBucketRisePatchFitHeaders
import Mathlib.Tactic

/-! Transport an untouched subtree, including its numeric directory and the handles used by later searches. -/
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

theorem Display.move
    (shown : Display c m h fb n tX w) (old : FleetHeaders c m h)
    (new_ : FleetHeaders post b k) (grow_ : Growth c post i) (keep : Preserves h k) :
    Display post b k fb n tX w := by
  induction n generalizing w with
  | zero =>
    rw [Display] at shown
    rw [shown.1]
    exact display_tip (grow_.seat shown.2 keep)
  | succ n ih =>
    have header : (b (post.page tX.1)).header=(m (c.page tX.1)).header :=
      shown.header old new_ grow_ keep
    have low := (shown.relabel old grow_ keep).2
    rw [Display] at shown ⊢
    obtain ⟨⟨active,v,rd,link⟩,⟨side,rfl,view_⟩,children⟩ := shown
    have addr := grow_.address _ active
    have same : tree post (n+1) tX=tree c (n+1) tX := by simp only [tree,grow_.tag]
    have labels (e) (mem : e∈PageCollectMachine.items (tree c (n+1) tX).2.dir) :
        Locate.addr post n e.data=Locate.addr c n e.data ∧
        physicalSlots c h n e.data=physicalSlots post k n e.data := by
      obtain ⟨a,hit,eq⟩ := child_label (c:=c) (t:=tX) mem
      obtain ⟨_,child⟩ := children a hit
      rw [←eq]
      exact child.relabel old grow_ keep
    have pass := NavigationSpliceRepack.projected keep
    rw [header]
    refine ⟨⟨(grow_.active _).mpr (Or.inr active),v,?_,?_⟩,⟨side,rfl,?_,?_,view_.edge.mono pass⟩,?_⟩
    · rw [addr];exact keep _ _ rd
    · rw [grow_.back _ active];exact link
    · obtain ⟨row,r,lk,ptr,path⟩ := view_.numeric
      rw [same,addr]
      exact ⟨row,r,keep _ _ lk,ptr,ordinary_names (fun e he => (labels e he).1) (path.mono pass)⟩
    · obtain ⟨hi,nav⟩ := view_.historical
      rw [same,←low,grow_.tag]
      obtain ⟨j,d,key,lk,path,rest⟩ := (nav.mono pass).get
      exact ⟨hi,j,d,key,lk,seek_names (fun e he => (labels e he).1)
        (seek_slots path (fun e he => (labels e he).2)),rest⟩
    · intro e he
      obtain ⟨_,child⟩ := children _ he
      exact ⟨_,ih child⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
