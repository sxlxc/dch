module

public import DCH.Hull.ChartBucketRisePatchSeedRoot
import Mathlib.Tactic

/-! Establish the update layout while admitting the second child and installing a new root. -/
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

open Patch (Plate sideArea Encased Face)
open NavigationRetirement (Owned)
open NavigationSpliceRepack (projected)
variable {α : Type} {addr flags_ : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Incremental.ResidentBase.Image} {reg : ℕ}

variable {s₀ : Sentinels.Symbolic.RecordKeys.Store ℕ} {node₁ node₂ : Item α}

variable {slice : Finset ℕ}

theorem link_seed (st : Stage c post epoch fb x z o a r u b source q)
    (made : Divided c post epoch fb x z o a r u v (b (c.page z.1)) A l k' j p d hd ord nav ord' nav')
    (inside : A⊆(a.kept (c.page z.1) u.heap).keys)
    (tip : ∀i,marker u.heap a.descriptor=some (.ptr i) → i∉A)
    (unused : ¬post.active (epoch.tree.fresh+2)) (reserve : ¬post.active epoch.tree.fresh)
    (earlier : z.1<epoch.tree.fresh) :
    ∃dst P b' names,link.Runs v dst 41175 (v.size+68) ∧
      Linked post P b b' v dst epoch z l k' p a.header hd (flags a r epoch) fb A names ∧
      Seed fb post.tag names.first dst.heap A names.page (platform names z)
        (rootPair (pointers post epoch p) (branch post (z.1,l)) (branch post (epoch.tree.fresh+2,k'))) := by
  obtain ⟨lo,hi,one,two⟩ := made.operands inside tip st earlier
  obtain ⟨src,first,m',register,add,ptr,ptr',back,back'⟩ := sibling_runs st made unused
  have left := one.move (add.projected A)
  have right := two.move (add.projected A)
  have unused' : ¬first.active epoch.tree.fresh := by
    intro hit
    exact reserve (((add.growth.active _).mp hit).resolve_left (by omega))
  have live : A⊆src.heap.keys := by
    intro i mem
    have prev := Payload.kept made.full (inside mem)
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp prev
    exact Finmap.mem_of_lookup_eq_some ((add.same _ prev
      (fun eq => (made.safe inside).2.1 (eq ▸ mem))).trans rd)
  have addr : pointers post epoch p (branch post (z.1,l))=c.page z.1 := by
    change Function.update post.page (epoch.tree.fresh+2) p z.1=_
    rw [Function.update_of_ne (show z.1≠epoch.tree.fresh+2 by omega),st.g.address _ st.active]
  have addr' : pointers post epoch p (branch post (epoch.tree.fresh+2,k'))=p := Function.update_self ..
  have leftBound := left.bound.changeSlot (next:=offsets z lo hi)
    (by exact (ite_eq_left (show z.1=z.1 from rfl)).symm)
  have rightBound := right.bound.changeSlot (next:=offsets z lo hi)
    (by exact (ite_eq_right (show epoch.tree.fresh+2≠z.1 by omega)).symm)
  rw [←add.growth.tag] at leftBound rightBound
  obtain ⟨dst,P,b',mid,top,d',hd',cs,ol,nl,call,fork,root_,first_,second_,seed_⟩ :=
    parent_seed (src:=src) add.detached unused' leftBound rightBound live
      (ptr.trans (congrArg Word.ptr addr.symm)) (ptr'.trans (congrArg Word.ptr addr'.symm))
  rw [add.growth.tag] at fork seed_
  let names : Names := ⟨first,m',src.heap,mid,top,d',hd',cs,ol,nl,lo,hi⟩
  have keep := NavigationSpliceRepack.projected (NavigationSpliceRepack.hide fork.save A.toList)
  have all_ := Routine.seq_runs 62 register call
  have size := register.output_size
  rw [←st.g.address _ st.active] at back
  exact ⟨dst,P,b',names,all_.mono (by decide) (by omega),
    ⟨add,fork,left.move keep,right.move keep,root_,first_.trans back,second_.trans back',live,earlier⟩,seed_ _⟩


end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
