module

public import DCH.Hull.ChartBucketRisePatchEndpoint
import Mathlib.Tactic

/-! End-to-end frame, owner and potential accounting after a bottom-page insertion with no overflow. -/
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

variable {N M : ℕ} {rs : List Sentinels.Symbolic.Report} {ticket : Point→ℕ}
    {ids : Finset ℕ} {layout_ : ℕ→Layout} {marks : ℕ→ℕ}
    {before : Seek.Full} {extra : Fin 16→Word} {dst' : Up.Wide}
local notation "ξ" => NavigationRoute.port
open Perturb Filter

theorem Reinserted.executed
    (insert_ : Reinserted c m (mask before.heap frame.keys) frame source epoch fb height nodeX ids
      layout_ marks x i before extra dst')
    (old : Endpoint c m before.heap frame epoch fb source w)
    (tree_ : StoredTree c m (mask before.heap frame.keys) source epoch fb ids layout_ marks height nodeX)
    (cover : Assigned ids height nodeX)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ)) :
    ∃post b next_,Executed c post b epoch x fb source frame before.heap dst'.heap next_ ∧
      post.root=c.root ∧ post.potential b (Split.inserted c epoch x)≤c.potential m epoch := by
  obtain ⟨post,b,mid,afterW,r,q,u,t,start_,made,fresh_⟩ := insert_
  obtain ⟨a,next_,now,again,shown⟩ := fresh_.current
  have growth_ := fresh_.growth_.growth_
  have cont := start_.entered.continuation
  have kept : Preserves before.heap u.heap := by
    rw [start_.returned.heap];exact start_.entered.preserved
  have prior : Retained c before.heap u.heap := by
    intro j live
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (line_live old.archive.index live)
    have read := mask_keep _ _ _ _ rd
    exact (kept _ _ read).trans read.symm
  have flight := made.flight start_ tree_.ready (extracted old.keep).1 degree_
  have final_ : Retained post u.heap dst'.heap := by
    intro j live
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (line_live start_.stage.old.index live)
    exact (mask_keep _ _ _ _ ((flight.retained j live).trans rd)).trans rd.symm
  refine ⟨reopen post t.1,b,next_,⟨⟨made.reclaimed.frame_,again.archive,again.stable,again.keys,?_,?_,
    _,_,_,_,_,now,made.assigned tree_.ready cover⟩,resume cont (fun _ _ rd => rd),
    prior.trans cont final_,?_⟩,?_,?_⟩
  · unfold Catalog
    rw [fresh_.symbolic.db_,fresh_.symbolic.bounds]
    exact start_.stage.keys_
  · rw [Display] at shown
    obtain ⟨_,⟨side,ptr,dir⟩,_⟩ := shown
    obtain ⟨_,rd,eq⟩ := dir.edge
    obtain ⟨row,read,rfl⟩ := LeafPage.Numeric.physical rd
    exact ⟨_,again.archive.index.joint.allocated _ now.ready.layers.active,now.ready.ptr,
      row,mask_keep _ _ _ _ read,eq.trans ptr.symm⟩
  · intro j live
    exact ⟨(growth_.active _).mpr (Or.inr live),growth_.address _ live,growth_.back _ live⟩
  · change Word.ptr (post.page t.1)=c.root
    rw [←made.ascended.root_,growth_.address _ tree_.ready.layers.active,tree_.ready.ptr]
  · unfold Config.potential
    rw [fresh_.symbolic.db_]
    exact start_.entered.assets

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
