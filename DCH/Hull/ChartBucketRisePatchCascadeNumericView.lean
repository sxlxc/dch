module

public import DCH.Hull.ChartBucketRisePatchCascadeNumericRows
import Mathlib.Tactic

/-! Recover both search directories and child bounds from the two separate numeric and historical allocations. -/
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

theorem borrow {l : Page ℕ}
    (lay : Foot id (Pin id slots fb tag h₀) h₀ l pin_ A)
    (member : elem∈PageCollectMachine.items l) :
    ∃u j,Pin id slots fb tag h₀ elem u j := by
  induction lay with
  | tip _ pin =>
    have eq := List.mem_singleton.mp member
    subst elem
    exact ⟨_,_,pin⟩
  | fork _ _ _ _ _ _ _ _ il ir =>
    exact (List.mem_append.mp member).elim il ir

theorem transfer
    (lay : Foot id (Pin id slots fb tag h₀) h₀ st.dir pin_ A)
    (inside : ∀i∈localRows a p,h₁.lookup i=h₀.lookup i)
    (outside : ∀e∈PageCollectMachine.items st.dir,∀u j,
      Pin id slots fb tag h₀ e u j → Pin id (Carry.slot h₁) fb tag h₁ e u j) :
    Transfer h₀ h₁ p a st := by
  refine ⟨fun _ hi _ rd => (inside _ hi).trans rd,?_⟩
  intro e he d l r m prev
  obtain ⟨u,j,pin⟩ := borrow lay he
  exact prev.copy pin (outside e he u j pin)

theorem relabel {α : Type} {addr : α→ℕ} {l : Page α}
    (path : Stored (fun v => id v.data) h₀ (directory (Patch.mapped addr l)) root_) :
    Stored (fun v => addr v.data) h₀ (directory l) root_ := by
  induction l generalizing root_ with
  | tip e =>
    rw [Patch.mapped,directory] at path
    cases path with | tip leaf => exact .tip leaf
  | fork _ _ _ _ _ _ il ir =>
    rw [Patch.mapped,directory] at path
    cases path with | fork cut val cell left right => exact .fork cut val cell (il left) (ir right)

theorem Independent.bound
    (num : Independent (Arena.project h) p a st)
    (current : Room h fb tag p a st) :
    Bounds id (Carry.slot (Arena.project h)) fb tag (Arena.project h) (item p st.dir) := by
  obtain ⟨f,pin,A,pg,_,house,_,_,lay⟩ := current
  have view_ := lay.binding (fun _ _ rd => rd)
  obtain ⟨_,_,_,_,_,lo,hi,_⟩ := (house.face.sidecar view_).get
  obtain ⟨r,rd⟩ := house.face.page
  have slot_ := Carry.low_eq ⟨_,_,⟨_,rd,rfl⟩,house.face.header,⟨_,house.face.side,rfl⟩⟩
  obtain ⟨l,u,m,desc,base⟩ := num.descriptor
  obtain ⟨_,_,given⟩ := house.face.desc
  rw [house.desc] at desc
  have eq : m=f.mark := Word.ptr.inj (congrFun (Option.some.inj (desc.symm.trans given)) 2)
  subst m
  obtain ⟨low_,high_⟩ := base (Transfer.more (fun _ _ rd => rd))
  rw [←pg]
  constructor
  · intro e mem
    obtain rfl : e=item f.page st.dir := by simpa [PageCollectMachine.items] using mem
    exact ⟨_,_,rd,rfl,⟨l,u,_,desc,low_,high_,.tip house.face.mark⟩⟩
  · simp only [item,id_eq,slot_]
    exact ⟨f.header,f.side,f.high,⟨_,rd,rfl⟩,house.face.header,⟨_,house.face.side,rfl⟩,
      ⟨_,house.face.side,rfl⟩,lo,hi,view_.valid⟩

theorem Independent.directoryAt {ok : Tier n → Prop} {t : Tier (n+1)}
    (num : Independent (Arena.project h) (c.page t.1) a (namedStore c c.page n t))
    (current : Room h fb c.tag (c.page t.1) a (namedStore c c.page n t))
    (valid : Well n ok t.2.dir) :
    ∃side,DirectoryAt c h fb n t a.header side := by
  obtain ⟨f,pin,A,pg,arity,house,_,_,lay⟩ := current
  obtain ⟨root_,⟨r,row,first_⟩,path⟩ := num.numeric
  have numeric := path (Transfer.more (fun _ _ rd => rd))
  have canon := canonical_tree valid c
  unfold namedStore at lay numeric
  simp only [Sentinels.Symbolic.RecordKeys.Store.named] at lay numeric
  rw [←mapped_tree c n t.2.dir] at lay numeric
  have typed := Patch.Foot.relabel canon lay
  have binding := typed.binding (fun _ _ rd => rd)
  obtain ⟨_,read⟩ := house.face.page
  rw [pg] at read
  obtain ⟨v,rd,eq⟩ := LeafPage.Numeric.physical row
  have slot_ : physicalSlots c h (n+1) (tree c (n+1) t)=f.low := by
    apply Carry.low_eq
    change Carry.Low _ (c.page t.1) _
    exact ⟨f.header,f.side,⟨_,read,rfl⟩,house.face.header,⟨_,house.face.side,rfl⟩⟩
  refine ⟨f.side,⟨v,root_,rd,(congrFun eq 0).trans first_,relabel numeric⟩,
    ⟨f.high,?_⟩,by rw [house.header];exact house.face.header⟩
  have view_ := house.face.sidecar binding
  rw [arity] at view_
  rw [slot_]
  exact view_

end Numeric

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
