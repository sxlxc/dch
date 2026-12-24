module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericRepack
import Mathlib.Tactic

/-! A repack creates both the editable historical plate and the independent numeric arena used for public queries. -/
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
open PageEditMachine (keyRow descRow)
open QueryPageMachine (endpoint)
open BTree.Addressed.DirectoryMachine (Stored)
variable {h₀ h₁ h₂ : Rows 4} {lo hi root_ : ℕ}

namespace Numeric
open NavigationCommit (core ParentTip)
open NavigationRetirement (Owned)
open PagePackMachine (Forest)
open Arena (clearedRows)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flag : α→ℕ}
  {s₀ s₁ s₂ : NavigationPageArena.Mem}
  {fallback : Item α} {xs : List (Item α)} {arity : ℕ}
  {prev old : List ℕ} {cell hd_ : ℕ} {head : Word}
  {image : Incremental.ResidentBase.Image}

open NavigationRepack (Resident)
open Patch (Encased)
open NavigationPublishSplit (available_kept)
local notation "Packed" => Sentinels.Symbolic.RecordKeys.Store.pack
variable {ys : List (Item ℕ)} {firstKey : Item ℕ}

structure Duplex (h : Rows 6) (fb : Row) (tag : Point→ℕ) (p : ℕ) (a : Layout)
    (st : Sentinels.Symbolic.RecordKeys.Store ℕ) : Prop where
  room : Room h fb tag p a st
  numeric : Independent (Arena.project h) p a st

theorem Duplex.more (view_ : Duplex h fb tag p a st) (sub : Kept (Arena.project h) (Arena.project k)) :
    Duplex k fb tag p a st := ⟨view_.room.mono sub,view_.numeric.move (.more sub)⟩

theorem extend_encased
    (old : Encased id slots fb tag base h hd st)
    (later : Preserves h k) : Encased id slots fb tag base k hd st := by
  obtain ⟨side,l,u,p,A,ns,plate,edge,owned,cover⟩ := old.at_
  refine ⟨side,l,u,p,A,ns,plate.mono (NavigationSpliceRepack.projected later),edge.mono (NavigationSpliceRepack.projected later),
    owned.move ?_ ?_,cover⟩
  · obtain ⟨_,rd,_⟩ := owned.head
    exact (later _ _ rd).trans rd.symm
  · intro i hit
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (owned.managed.live (List.mem_toFinset.mpr hit))
    exact (later _ _ rd).trans rd.symm

theorem mapped_id (l : Page ℕ) : Patch.mapped id l=l := by
  induction l with
  | tip e => rfl
  | fork _ _ _ _ _ _ il ir => simp only [Patch.mapped,il,ir]

theorem dual {time peak}
    (resident : Resident s₀.heap p a.descriptor a.header image n prev old)
    (first : s₀.reg 17=NavigationChildren.start a.children)
    (present : ys≠[]) (dest : s₀.reg 45=.ptr p) (count : s₀.reg 40=.scalar (arity:ℝ))
    (tip : Ref id (NavigationPublishSplit.available s₀.heap p a.descriptor a.header prev old) (.tip firstKey) i)
    (stream : Forest id (NavigationPublishSplit.available s₀.heap p a.descriptor a.header prev old)
      (NavigationChildren.start a.children) (ys.map Page.tip))
    (bounds : ∀e∈ys,Bounds id slots fb tag (NavigationPublishSplit.available s₀.heap p a.descriptor a.header prev old) e)
    (call : NavigationRepack.program.Runs s₀ s₁ time peak)
    (later : Preserves s₁.heap h)
    (post_ : NavigationPublishSplit.Published id slots fb tag h p a.descriptor a.header image n a.ordinary a.history
      (Packed firstKey ys arity).ret w)
    (chain : Sequence (Arena.project h) a.children)
    (pins : Pointers (Arena.project h) a.children ys) :
    Duplex h fb tag p a (Packed firstKey ys arity).ret := by
  have num := repack resident first present dest count tip stream bounds call later rfl
    post_.resident.receipt chain pins
  have plate := Patch.plate_repack s₀ resident first present dest count tip stream bounds
    (fun _ _ rd => rd) call
  obtain ⟨_,os,ns,_,_,_,_,run,_,_,_,_,_,_,_,_,_,_,_,_,fixed,_⟩ :=
    NavigationRepack.repack_preserving_runs id slots id id s₀ p firstKey ys arity prev old
      resident first (fun bad => (present bad).elim) dest count tip stream
      (fun e he => bounds e (by simpa [present] using he))
  have live : Kept (NavigationPublishSplit.available s₀.heap p a.descriptor a.header prev old) (Arena.project h) := by
    apply fun pre : Kept (NavigationPublishSplit.available s₀.heap p a.descriptor a.header prev old) (Arena.project s₁.heap) => fun i r hit => NavigationSpliceRepack.projected later i r (pre i r hit)
    rw [PairPage.identical call run]
    simp only [id_eq] at fixed
    rw [NavigationPublishSplit.available,←fixed]
    exact available_kept _ p a.descriptor a.header os ns
  have seen := room_created post_ (extend_encased plate later) live
  rw [mapped_id] at seen
  exact ⟨seen,num⟩

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
