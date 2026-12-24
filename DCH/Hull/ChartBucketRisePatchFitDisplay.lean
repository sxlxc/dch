module

public import DCH.Hull.ChartBucketRisePatchFitStorage
import Mathlib.Tactic

/-! Re-establish both writable and searchable views on the selected bottom page in the final heap. -/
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

variable (st_ : Loaded c post epoch fb x z o a r u b source q frame)
    (record_ : FitPage c post b epoch fb x z o a r' u v A l j ord nav side left_ right_ root)
    (later : Preserves (mask v.heap B) k)
    (inside : B∪images post b⊆A)

include record_ later inside in
theorem fit_preserved (hit : i∈(Flat.updated a r' epoch j ord nav).mask (c.page z.1)) :
    k.lookup i=v.heap.lookup i := by
  have clean_ : B⊆((Flat.updated a r' epoch j ord nav).kept (c.page z.1) v.heap).keys :=
    (Finset.subset_union_left.trans inside).trans (record_.guard_.safe.trans (Payload.kept record_.one.made.keep))
  have built := record_.one.made
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp ((real built.resident built.spine built.head) _ hit)
  exact (later _ _ ((lookup_mask _ (fun bad => off (clean_ bad) hit)).trans rd)).trans rd.symm

include st_ record_ later inside in
theorem fit_writable
    (final_ : Flight post b epoch.db u.heap k (c.page z.1))
    (payload : Preserves source k) :
    Writable post b k source fb (z.1,l) (Flat.updated a r' epoch j ord nav) := by
  have kept := fit_storage st_ record_ later inside final_
  have align := fit_alignment st_ record_ later inside
  have tab := fit_table st_ record_
  have phys := kept.physical
  refine ⟨(st_.g.active _).mpr (Or.inr st_.active),kept,⟨⟨_,_,phys.contents⟩,phys.spine,phys.head,
    tab.distinct,tab.measured,tab.ordinary,tab.history,phys.live,?_,tab.canonical,move align (mask_keep _ _)⟩,align⟩
  intro i row rd
  exact ((Flat.updated a r' epoch j ord nav).outside (post.page z.1) k
    (off (Finmap.mem_of_lookup_eq_some (tab.keys _ _ rd)))).trans (payload _ _ rd)

include st_ record_ later inside in
theorem fit_display
    (final_ : Flight post b epoch.db u.heap k (c.page z.1))
    (linked : LinkedHead post u.heap z.1) :
    ∃side,Display post b (mask k (images post b)) fb 1 (z.1,l) (.ptr side) := by
  let next := Flat.updated a r' epoch j ord nav
  have addr := st_.g.address _ st_.active
  have active := linked.1
  have joint := final_.joint
  have member := joint.allocated _ active
  obtain ⟨row,rd,back⟩ := (final_.linked linked).2
  have align := fit_alignment st_ record_ later inside
  obtain ⟨root,side,lo,hi,⟨w,hit,ptr⟩,⟨hdr,head,edge⟩,raw,nav⟩ := record_.one.visible
  have free := fun (i) (h : i∈images post b) => images_off joint h member
  have pageRead : k.lookup (c.page z.1)=v.heap.lookup (c.page z.1) :=
    fit_preserved record_ later inside List.mem_cons_self
  have headRead : k.lookup a.header=v.heap.lookup a.header :=
    fit_preserved record_ later inside (by simp [Flat.updated,Layout.mask])
  rw [addr,pageRead] at rd
  obtain rfl := Option.some.inj (hit.symm.trans (LeafPage.data rd))
  have pass := NavigationSpliceRepack.projected (mask_both later inside)
  rw [mask_project v.heap] at pass
  have same : store post (z.1,l)=namedSide c l := by
    change namedSide post l=_
    simp only [namedSide,st_.g.tag]
  refine ⟨side,display_bottom (f:=flags a r' epoch) (left_:=lo) (right_:=hi) ?_ active joint⟩
  refine ⟨?_,?_,?_,?_⟩
  · rw [same]
    change ∃u r,(mask k (images post b)).lookup (post.page z.1)=some u ∧ _
    rw [lookup_mask _ (fun hit => (free _ hit).1 rfl),addr,pageRead]
    exact ⟨row,root,rd,ptr,back,raw.mono pass⟩
  · rw [same]
    exact nav.mono pass
  · change Held _ (b (post.page z.1)).header _ _
    refine ⟨hdr,?_,edge⟩
    rw [mask_project,lookup_mask _ (fun hit => (free _ hit).2 rfl),addr,←st_.reserved.physical.header,
      Arena.project_lookup,headRead,←Arena.project_lookup]
    exact head
  · intro e he
    obtain ⟨_,_,y,rfl,seat,_⟩ := aligned align he
    have eq : flags a r' epoch (PairPage.item post y).data=next.slot y.1 := by
      change Up.slots a.slot (epoch.tree.fresh+1) r'.loc (PairPage.name post y)=_
      by_cases h : y.1=epoch.tree.fresh+1 <;>
        simp [Up.slots,next,Flat.updated,PairPage.name,treeNamed,h]
    rw [eq]
    exact ⟨y,rfl,seat.mono (smaller _ _ _ _)⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
