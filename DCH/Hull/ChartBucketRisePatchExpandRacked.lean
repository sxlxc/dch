module

public import DCH.Hull.ChartBucketRisePatchExpand
import Mathlib.Tactic

/-! Every restored ancestor is an ordinary search page and an editable resident page under the actual new configuration. -/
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

theorem MountedRoom.more {tag : Point→ℕ} {st : Sentinels.Symbolic.RecordKeys.Store ℕ}
    (old : MountedRoom h fb tag p hd st)
    (keep : Kept (Arena.project h) (Arena.project k)) :
    MountedRoom k fb tag p hd st := by
  obtain ⟨f,pin,A,pg,head,arity,live,lay⟩ := old
  have same (i) (hit : i∈(Arena.project (F:=4) h).keys) :
      (Arena.project (F:=4) k).lookup i=(Arena.project h).lookup i := by
    obtain ⟨_,rd⟩ := Finmap.mem_iff.mp hit
    exact (keep _ _ rd).trans rd.symm
  exact ⟨f,pin,A,pg,head,arity,⟨live.toFace.move (fun _ hi => same _ (live.toFace.live hi)),
    keep _ _ live.read,keep _ _ live.descriptor⟩,lay.move (fun _ hi => same _ (lay.live hi))
      (fun _ _ _ _ pin => (pin.mono keep).addressed)⟩

theorem Expanded.data
    (ext : Expanded c post m b own k n db)
    (old : Reserved c m own (c.page parent.1) a)
    (made : Data c m k source fb n height parent a) :
    Data post b k source fb (n+2) height parent a := by
  have new_ := ext.growth_
  refine ⟨(new_.active _).mpr (Or.inr made.active),ext.reserved old made.stored made.active,
    made.ordinary,made.history,made.length,made.distinct,?_,?_,?_,?_⟩
  · rw [new_.address _ made.active]
    exact made.source_
  · exact made.young.weaken (fun j hj => ⟨hj.1.trans_le (Nat.le_add_right ..),
      (new_.active _).mpr (Or.inr hj.2)⟩)
  · intro page
    unfold namedStore;rw [new_.tag]
    exact made.canonical page
  · intro page agree
    have label : (namedStore post page (height+1) parent).dir=(namedStore c c.page (height+1) parent).dir := by
      unfold namedStore;rw [new_.tag]
      exact names_active made.young (fun i hi live =>
        (agree _ (hi.trans_le (Nat.le_add_right ..))).trans (new_.address _ live))
    rw [label,new_.address _ made.active]
    exact (made.children c.page (fun _ _ => rfl)).imp (fun _ _ hit => ext.edge hit)

theorem Expanded.racked
    (ext : Expanded c post m b own k n db)
    (old : Reserved c m own (c.page parent.1) a)
    (data : Data c m k source fb n height parent a)
    (made : Racked c m k fb height parent a) :
    Racked post b k fb height parent a := by
  have sub := NavigationSpliceRepack.projected (mask_subset ext.image k)
  have addr := ext.growth_.address _ data.active
  have same := ext.same data
  refine ⟨ext.reserved old made.reserved data.active,?_,?_,?_,?_⟩
  · rw [same,addr,ext.growth_.tag]
    exact made.room.mono sub
  · rw [same,addr]
    intro e hit
    rw [ext.growth_.tag]
    exact Carry.to_slot ((made.children _ hit).mono
      (NavigationSpliceRepack.projected (mask_subset ext.image _)))
  · have eq : key post post.page (height+2) parent=key c c.page (height+2) parent := by
      obtain ⟨j,st⟩ := parent
      rw [Carry.key_node,Carry.key_node]
      change post.page j=c.page j at addr
      rw [addr,Carry.datum,Carry.datum,ext.growth_.tag]
    dsimp only
    rw [eq,ext.growth_.tag]
    exact Carry.to_slot (made.root_.mono sub)
  · rw [same,addr,ext.growth_.tag]
    exact made.mounted.more sub

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
