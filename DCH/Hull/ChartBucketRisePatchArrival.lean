module

public import DCH.Hull.ChartBucketRisePatchFlight
import Mathlib.Tactic

/-! Discharge the registry and heap representation after the full charged fit, including the actual dummy and search-path reclamation. -/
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

theorem FitReturn.flight {y : Tier (height+1)}
    (made : FitReturn c post m b own frame source epoch fb height nodeX y layout_ x before mid r u dst remaining)
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ)) :
    Flight post b epoch.db u.heap (mask dst.heap frame.keys) (c.page (bottom c x height nodeX).1) := by
  obtain ⟨v,l,stack,trash,final_,small_,susp,_,_,ready⟩ := made.ascended.trace
  obtain ⟨after_,fwd,trace,tidy⟩ := ready.trace
  have observe := (trace.tracks state.layers ⟨rfl,rfl,fun _ _ => rfl⟩).2
  have more : Tracks post b (clean v.heap trash) (clean after_.heap trash) := by
    apply observe.enlarge start_.stage.g
    intro j hit away
    exact fwd.effect.outside _ (fun bad =>
      start_.new_areas eq j hit away (made.reclaimed.within (trace.cover bad)))
  have steady := Tracks.close more (start_.barriers state eq degree_ small_ susp) start_.frame_off tidy
  obtain ⟨_,_,_,_,_,_,_,one⟩ := small_.made
  exact (start_.stage.flight one.made).follow steady

theorem Flight.retained
    (done : Flight c m db h k p) : Retained c h k :=
  fun _ hi => done.registry _ (BucketMemory.Native.loc_mem c.registry hi none)

theorem Flight.linked
    (done : Flight c m db h k p)
    (linked : LinkedHead c h i) : LinkedHead c k i := by
  obtain ⟨live,row,read,ptr⟩ := linked
  have meta_ := done.metadata _ (done.joint.allocated _ live)
  obtain ⟨v,rd,_⟩ := (done.joint.fleet.slots _ (done.joint.allocated _ live)).ports
  rw [higher,higher,read,rd,Option.map_some,Option.map_some] at meta_
  exact ⟨live,v,rd,(congrFun (Option.some.inj meta_) 0).trans ptr⟩

theorem Flight.leaves
    (done : Flight c m db h k p)
    (nonleaf : ∀i,c.active i → (out.tree.extents i).height=0 → c.page i≠p) :
    LeafHeaders c m h k out := by
  intro i active leaf
  rw [sideWord,sideWord,done.header _ (done.joint.allocated _ active) (nonleaf _ active leaf)]

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
