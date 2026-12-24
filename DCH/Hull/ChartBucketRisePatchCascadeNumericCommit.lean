module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericPack
import Mathlib.Tactic

/-! Identify the installed parent descriptor and page root by the writes of the physical commit routine. -/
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

structure Repointed (h : Rows 4) (p d lo hi root_ : ℕ) : Prop where
  entry : Held h p 0 (.ptr root_)
  desc : ∃m,h.lookup d=some (descRow lo hi m)

theorem at_repoint {time peak}
    (dest : s₀.reg 45=.ptr p) (ptr : s₀.reg 0=.ptr cell)
    (tip : ParentTip s₀.heap p d hd old image)
    (read : (core s₀.heap p d hd old).lookup cell=some (descRow lo hi root_))
    (call : (NavigationCommit.repoint.code 0).Runs s₀ s₁ time peak) :
    Repointed (Arena.project s₁.heap) p d lo hi root_ := by
  obtain ⟨hdr,pR,link⟩ := tip.field
  obtain ⟨data,i,td,branch,empty,_⟩ := tip.descriptor
  rw [NavigationPageArena.flat] at read
  obtain ⟨input,rd,shape⟩ := LeafPage.Numeric.physical (localKept _ _ _ _ read)
  have fl : input 0=.ptr lo := congrFun shape 0
  have fr : input 1=.ptr hi := congrFun shape 1
  have ft : input 2=.ptr root_ := congrFun shape 2
  let patched := Function.update (Function.update data 0 (.ptr lo)) 1 (.ptr hi)
  let published := Function.update hdr 0 (.ptr root_)
  let h := (s₀.heap.insert d patched).insert p published
  let v := (((s₀.put 4 (.ptr lo)).put 5 (.ptr hi)).put 6 (.ptr root_)).put 7 (.ptr d)
  let t : NavigationCommit.Mem := ⟨v.reg,h⟩
  have ev : NavigationCommit.repoint.exec s₀=some t := by
    simp [NavigationCommit.repoint,ops,Script.exec,Atom.exec,Store.put,Function.update,ptr,rd,fl,fr,ft,dest,pR,link,td,
      Finmap.lookup_insert_of_ne _ tip.distinct.symm,published,patched,h,v,t]
  rw [PairPage.identical call (NavigationCommit.repoint.sound _ ev).1]
  have outPage : t.heap.lookup p=some published := Finmap.lookup_insert _
  have outDesc : t.heap.lookup d=some patched :=
    (Finmap.lookup_insert_of_ne _ tip.distinct).trans (Finmap.lookup_insert _)
  refine ⟨⟨Arena.dataFields published,by rw [Arena.project_lookup,outPage];rfl,rfl⟩,i,?_⟩
  rw [Arena.project_lookup,outDesc]
  apply congrArg some;funext f;fin_cases f <;> first | rfl | exact branch | exact empty

theorem at_commit {time peak} {s : Sentinels.Symbolic.RecordKeys.Store α}
    (base : SecondaryHeader.At s₀.heap p hd image n)
    (owned : Owned s₀.heap hd old) (private_ : NavigationRetirement.Foreign old p hd image)
    (dest : s₀.reg 45=.ptr p) (ptr : s₀.reg 0=.ptr cell) (arity : s₀.reg 40=.scalar (s.arity:ℝ))
    (tip : ParentTip s₀.heap p d hd old image)
    (page : Ref addr (core s₀.heap p d hd old) s.dir cell)
    (canonical : NavigationTraversal.Canonical s.dir)
    (children : ∀e∈PageCollectMachine.items s.dir,Bounds addr flag fb tag (core s₀.heap p d hd old) e)
    (read : (core s₀.heap p d hd old).lookup cell=some (descRow lo hi root_))
    (call : NavigationCommit.program.Runs s₀ s₁ time peak) :
    Repointed (Arena.project s₁.heap) p d lo hi root_ := by
  obtain ⟨t,_,edit,_,_,where_,count,source,sec,before,_,_⟩ :=
    NavigationCommit.repoint_runs addr flag id s₀ p s old base owned private_ dest ptr tip page canonical children
  obtain ⟨u,_,_,_,_,finish,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,other,_⟩ :=
    NavigationRenewal.renew_runs addr flag id id t p s old sec before private_
      (where_.trans dest) (count.trans arity) source
  obtain ⟨⟨r,rd,port⟩,m,desc⟩ := at_repoint dest ptr tip read edit
  rw [PairPage.identical call (Routine.seq_runs 0 edit finish)]
  have same (i) (ne : i≠hd) (off : i∉old) (v) (hit : (Arena.project (F:=4) t.heap).lookup i=some v) :
      (Arena.project (F:=4) u.heap).lookup i=some v := by
    obtain ⟨_,lookup_,_⟩ := LeafPage.Numeric.physical hit
    rw [Arena.project_lookup,other _ ne off (Finmap.mem_of_lookup_eq_some lookup_),←Arena.project_lookup]
    exact hit
  exact ⟨⟨r,same _ base.distinct private_.1 _ rd,port⟩,m,same _ tip.external.1 tip.external.2.1 _ desc⟩

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
