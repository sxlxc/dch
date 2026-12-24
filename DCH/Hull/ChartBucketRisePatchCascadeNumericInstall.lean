module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericDuplex
import Mathlib.Tactic

/-! The newly allocated sibling receives both directory representations at the addresses produced by the physical allocator. -/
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

theorem install {time peak}
    (first : s₀.reg 17=NavigationChildren.start a.children)
    (present : ys≠[]) (count : s₀.reg 40=.scalar (arity:ℝ))
    (tip : Ref id (Arena.project s₀.heap) (.tip firstKey) i)
    (stream : Forest id (Arena.project s₀.heap) (NavigationChildren.start a.children) (ys.map Page.tip))
    (bounds : ∀e∈ys,Bounds id slots fb tag (Arena.project s₀.heap) e)
    (call : NavigationInstall.program.Runs s₀ s₁ time peak)
    (where_ : s₁.reg 45=.ptr p)
    (later : Preserves s₁.heap h)
    (post_ : NavigationPublishSplit.Published id slots fb tag h p a.descriptor a.header emptyImage 0 a.ordinary a.history
      (Packed firstKey ys arity).ret w)
    (chain : Sequence (Arena.project h) a.children)
    (pins : Pointers (Arena.project h) a.children ys) :
    Duplex h fb tag p a (Packed firstKey ys arity).ret := by
  obtain ⟨t,r,d,header_,_,mk,_,seed,res,_,_,arity_,hd,_,_,_,old,fresh,_⟩ := NavigationResidentCreate.create_runs s₀ (NavigationChildren.start a.children) first
  have kept : Kept (Arena.project s₀.heap) (core t.heap r d header_ []) := by
    rw [NavigationPageArena.flat];intro j row rd
    have live : j∈s₀.heap.keys := (Arena.project_keys s₀.heap) ▸ Finmap.mem_of_lookup_eq_some rd
    have nr : j≠r := fun eq => fresh r (by simp) (eq ▸ live)
    have nd : j≠d := fun eq => fresh d (by simp) (eq ▸ live)
    have na : j≠header_ := fun eq => fresh header_ (by simp) (eq ▸ live)
    simp only [Arena.clearedRows_lookup,List.mem_cons,List.not_mem_nil,or_false,nr,nd,na,↓reduceIte,Arena.project_lookup,old j live]
    simpa only [Arena.project_lookup] using rd
  obtain ⟨u,os,_,_,_,_,_,build,_,_,_,ptr,state,_⟩ :=
    NavigationRepack.repack_preserving_runs id slots id id t r firstKey ys arity [] [] seed hd
      (fun bad => (present bad).elim) res (arity_.trans count) (tip.mono kept) (stream.mono kept)
      (fun e mem => (bounds e (by simpa [present] using mem)).mono kept)
  have eq := PairPage.identical call (Routine.seq_runs 0 mk build)
  subst s₁
  have match_ : r=p := Word.ptr.inj (ptr.symm.trans where_)
  subst r
  obtain ⟨_,read,desc⟩ := state.tip.field
  obtain ⟨_,at_,header,_⟩ := state.base.ports
  obtain ⟨_,other,desc'⟩ := post_.resident.tip.field
  obtain ⟨_,after_,hdr,_⟩ := post_.resident.base.ports
  have same : d=a.descriptor := by
    obtain eq := Option.some.inj ((later _ _ (localKept _ os _ _ read)).symm.trans
      (localKept _ a.ordinary _ _ other))
    rw [eq] at desc
    exact Word.ptr.inj (desc.symm.trans desc')
  have same' : header_=a.header := by
    obtain eq := Option.some.inj ((later _ _ (localKept _ os _ _ at_)).symm.trans
      (localKept _ a.ordinary _ _ after_))
    rw [eq] at header
    exact Word.ptr.inj (header.symm.trans hdr)
  subst d header_
  exact dual seed hd present res (arity_.trans count) (tip.mono kept) (stream.mono kept)
    (fun e mem => (bounds e mem).mono kept) build later post_ chain pins

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
