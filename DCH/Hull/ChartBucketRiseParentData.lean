module

public import DCH.Hull.ChartBucketRiseAncestor
import Mathlib.Tactic

/-! Specialize the internal-page interface to the new two-child root.
The same interface persists after any native secondary transition
and when the next free identifier grows. -/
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

variable {base : ℕ} {left right : Parent}

theorem on_pair (old : Crown c m h source fb i left right L R T)
    (low : left.1<base) (high : right.1<base) :
    Data c m h source fb base 0 (Sentinels.Symbolic.pair i left right) T := by
  have one := old.children.first
  have two := old.children.second
  obtain ⟨u,v,cs_,eqL,eqR,ne⟩ := old.spine
  refine ⟨old.active,old.parent,old.ordinary,old.history.trans (by change 28≤4+6*(3*2+1);decide),by rw [cs_];rfl,
    ?_,old.keys,.link (.tip (t:=left) ⟨low,one.active⟩) (.tip (t:=right) ⟨high,two.active⟩),
    fun page => .link (.tip (Carry.key c page 1 left)) (.tip (Carry.key c page 1 right)),?_⟩
  · simp [cs_,eqL,eqR,ne]
  · intro page same
    change List.Forall₂ _ T.children [Carry.key c page 1 left,Carry.key c page 1 right]
    have addr (y : Parent) (small : y.1<base) : Carry.key c page 1 y=Carry.key c c.page 1 y := by
      obtain ⟨j,s⟩ := y
      rw [Carry.key_node,Carry.key_node,same j small]
    rw [cs_,addr left low,addr right high]
    refine .cons ?_ (.cons ?_ .nil)
    · rw [Edge,eqL]
      exact ⟨descriptor one.reserved.physical,old.low,left.1,one.active,rfl⟩
    · rw [Edge,eqR]
      exact ⟨descriptor two.reserved.physical,old.high,right.1,two.active,rfl⟩

theorem relabel (old : Data c m h source fb base height parent T) (more : base≤j) :
    Data c m h source fb j height parent T :=
  ⟨old.active,old.stored,old.ordinary,old.history,old.length,old.distinct,old.source_,
    old.young.weaken (fun _ hx => ⟨hx.1.trans_le more,hx.2⟩),old.canonical,
    fun _ agree => old.children _ (fun _ h => agree _ (h.trans_le more))⟩

theorem advance_edge {u : Cell} {e : Element} (mv : PageMotion c m h epoch fb p T e' b k out)
    (old : Edge c m h fb p T u e) : Edge (atExtra c e') b k fb p T u e := by
  obtain ⟨ptr,read,i,active,eq⟩ := old
  refine ⟨?_,⟨(mv.lower.ref read.1).mono mv.memory,
    Carry.to_slot (mv.bounds active eq read.2)⟩,i,active,eq⟩
  obtain ⟨row,rd,key⟩ := ptr
  have member := mv.archive.index.joint.allocated _ active
  rw [eq] at rd ⊢
  refine ⟨row,?_,key⟩
  rw [Arena.project_lookup,mv.step.pages _ member,←Arena.project_lookup]
  exact rd

theorem advance_page (archive : Archive c h m epoch (frozen c m h) fb)
    (pub : Public c h) (payload : Preserves source (frozen c m h))
    (step : (atExtra c e').step h k m b out.db)
    (old : Data c m h source fb base height parent T) :
    Data (atExtra c e') b k source fb base height parent T := by
  have member := archive.index.joint.allocated _ old.active
  have mv := advance archive pub step old.stored member
  refine ⟨old.active,reserved archive pub step old.stored member,old.ordinary,old.history,
    old.length,old.distinct,?_,old.young,old.canonical,?_⟩
  · intro i row rd
    rw [←mv.unchanged] at payload
    exact (T.outside _ _ (off (Finmap.mem_of_lookup_eq_some (old.source_ _ _ rd)))).trans
      (mask_keep _ _ _ _ (payload _ _ rd))
  · intro page same
    exact (old.children _ same).imp (fun _ _ edge => advance_edge mv edge)

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
