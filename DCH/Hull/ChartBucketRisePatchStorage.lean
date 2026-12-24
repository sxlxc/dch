module

public import DCH.Hull.ChartBucketRisePatchMetadata
import Mathlib.Tactic

/-! Re-establish the resident layout after an in-place page return. The old ordinary directory remains in its release chain, and the historical directory supplies the refreshed numeric routes. -/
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

open Patch (Shell Ports Face Mutation)
variable {face_ : Shell} {pin_ pin' : Ports}

theorem retainStorage (phys : Storage h face_.page slot a)
    (descr : a.descriptor=face_.descriptor) (hdr : a.header=face_.header)
    (old : Patch.Face (Arena.project h) face_ pin_)
    (made : Patch.Mounted (Arena.project k) face_ pin') (change_ : Mutation h k A)
    (cell_ : ∀u∈a.children,u.address∉A) (images_ : ∀i∈slot.image.rows,i∉A)
    (head_ : face_.header∉A) (mark_ : face_.mark∉A) :
    Storage k face_.page slot a := by
  have occ := phys.contents
  have reduced : Mutation (externalHeap h a.children) (externalHeap k a.children) A :=
    change_.trim (cells a.children)
  have local_ : Mutation (vault a h) (vault a k) A := reduced.trim a.ordinary
  obtain ⟨page,read,eq⟩ := LeafPage.Numeric.physical made.read
  obtain ⟨desc,rd,shape⟩ := LeafPage.Numeric.physical made.descriptor
  rw [←descr] at rd
  obtain ⟨_,pr,_⟩ := occ.tip.field
  obtain ⟨r,i,dr,tag_,_,entry⟩ := occ.tip.descriptor
  obtain ⟨freeP,freeC,_⟩ := exposed (a:=a) (h:=h) pr
  obtain ⟨freeD,freeE,origin⟩ := exposed (a:=a) (h:=h) dr
  have page_ : (vault a k).lookup face_.page=some page :=
    (expose freeP freeC k).trans read
  have desc_ : (vault a k).lookup a.descriptor=some desc :=
    (expose freeD freeE k).trans rd
  have field : page 3=.ptr a.descriptor := by rw [descr];exact congrFun eq 3
  have base_ : Parametric.SecondaryHeader.At (vault a k) face_.page a.header slot.image slot.history := by
    obtain ⟨v,read_,head⟩ := occ.base.header
    refine ⟨⟨_,page_,?_,?_⟩,⟨_,(local_.outside _ (hdr ▸ head_)).trans read_,head⟩,
      occ.base.state.mono (fun i hi => local_.outside _ (images_ i hi)),occ.base.distinct,
      occ.base.resident_external,occ.base.header_external,occ.base.count⟩
    · rw [hdr];exact congrFun eq 1
    · rw [hdr];exact congrFun eq 2
  have marker_ : i=face_.mark := by
    obtain ⟨_,_,oldD⟩ := old.desc
    obtain ⟨s,oldRow,bound⟩ := LeafPage.Numeric.physical oldD
    rw [←descr] at oldRow
    obtain rfl := Option.some.inj (origin.symm.trans oldRow)
    exact Word.ptr.inj (tag_.symm.trans (congrFun bound 2))
  subst i
  obtain ⟨row,head,ptr⟩ := phys.head
  obtain ⟨v,hit,edge,_⟩ := change_.link head
  refine ⟨⟨reduced.owned occ.receipt,base_,local_.owned occ.nav,occ.external,
    ⟨⟨_,page_,field⟩,⟨_,_,desc_,congrFun shape 2,congrFun shape 3,?_⟩,occ.tip.distinct,occ.tip.external⟩⟩,
    ⟨phys.spine.unique,phys.spine.chain.move (fun u hu => change_.outside _ (cell_ u hu))⟩,
    ⟨_,hit,edge.trans ptr⟩,phys.header⟩
  rw [←NavigationSpliceRepack.projectedCore] at entry ⊢
  simp only [Arena.project_lookup,Arena.clearedRows_lookup,externalHeap,change_.outside _ mark_]
  simpa only [Arena.project_lookup,Arena.clearedRows_lookup,externalHeap] using entry

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
