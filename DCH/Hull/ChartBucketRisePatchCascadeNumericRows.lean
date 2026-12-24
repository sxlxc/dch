module

public import DCH.Hull.ChartBucketRisePatchFitIdentity
import Mathlib.Tactic

/-! Characterize the records borrowed by an ordinary numeric directory rebuilt independently of its historical sidecar. -/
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

structure Terminal (h : Rows 4) (e : Item ℕ) (d lo hi root_ : ℕ) : Prop where
  page : Held h e.data 3 (.ptr d)
  descriptor : h.lookup d=some (descRow lo hi root_)
  lower : h.lookup lo=some (keyRow (endpoint e.lo))
  upper : h.lookup hi=some (keyRow (endpoint e.hi))
  leaf : Stored (fun v => id v.data) h (directory (.tip e)) root_

theorem terminal (pin : Pin id slots fb tag h₀ elem pin_ i) :
    Terminal h₀ elem pin_.descriptor pin_.first pin_.last pin_.root :=
  ⟨pin.ptr,pin.supply.desc,pin.supply.lower,pin.supply.upper,pin.supply.dir⟩

theorem Terminal.copy
    (prev : Terminal h₀ elem d lo hi root_)
    (old : Pin id slots fb tag h₀ elem pin_ i)
    (new_ : Pin id (Carry.slot h₁) fb tag h₁ elem pin_ i) :
    Terminal h₁ elem d lo hi root_ := by
  obtain rfl := Word.ptr.inj (Carry.field_unique prev.page old.ptr)
  have eq := Option.some.inj (prev.descriptor.symm.trans old.supply.desc)
  have lower := Word.ptr.inj (congrFun eq 0)
  have upper := Word.ptr.inj (congrFun eq 1)
  have root := Word.ptr.inj (congrFun eq 2)
  rw [lower,upper,root]
  exact terminal new_

theorem Terminal.more
    (prev : Terminal h₀ elem d lo hi root_) (keep : Kept h₀ h₁) :
    Terminal h₁ elem d lo hi root_ :=
  ⟨prev.page.mono keep,keep _ _ prev.descriptor,keep _ _ prev.lower,keep _ _ prev.upper,
    prev.leaf.mono keep⟩

def localRows (a : Layout) (p : ℕ) :=
  p::a.descriptor::(a.ordinary++cells a.children)

structure Transfer (h k : Rows 4) (p : ℕ) (a : Layout) (st : Sentinels.Symbolic.RecordKeys.Store ℕ) : Prop where
  inside : ∀i∈localRows a p,∀r,h.lookup i=some r → k.lookup i=some r
  outside : ∀e∈PageCollectMachine.items st.dir,∀d lo hi m,
    Terminal h e d lo hi m → Terminal k e d lo hi m

theorem Transfer.more (keep : Kept h₀ h₁) : Transfer h₀ h₁ p a st :=
  ⟨fun i _ => keep i,fun _ _ _ _ _ _ prior => prior.more keep⟩

theorem Transfer.trans (one : Transfer h₀ h₁ p a st) (two : Transfer h₁ h₂ p a st) :
    Transfer h₀ h₂ p a st :=
  ⟨fun _ hi _ rd => two.inside _ hi _ (one.inside _ hi _ rd),
    fun e he _ _ _ _ pin => two.outside e he _ _ _ _ (one.outside e he _ _ _ _ pin)⟩

structure Independent (h : Rows 4) (p : ℕ) (a : Layout) (st : Sentinels.Symbolic.RecordKeys.Store ℕ) : Prop where
  numeric : ∃r,Held h p 0 (.ptr r) ∧
    ∀{k},Transfer h k p a st → Stored (fun v => id v.data) k (directory st.dir) r
  descriptor : ∃l r m,h.lookup a.descriptor=some (descRow l r m) ∧
    ∀{k},Transfer h k p a st → k.lookup l=some (keyRow (endpoint st.dir.low)) ∧
      k.lookup r=some (keyRow (endpoint st.dir.high))

theorem Independent.move (num : Independent h₀ p a st) (mv : Transfer h₀ h₁ p a st) :
    Independent h₁ p a st := by
  obtain ⟨⟨r,⟨v,rd,ptr⟩,path⟩,l,u,m,desc,base⟩ := num
  exact ⟨⟨r,⟨v,mv.inside _ List.mem_cons_self _ rd,ptr⟩,fun next => path (mv.trans next)⟩,
    l,u,m,mv.inside _ (List.mem_cons_of_mem _ List.mem_cons_self) _ desc,fun next => base (mv.trans next)⟩

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
