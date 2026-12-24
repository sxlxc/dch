module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterLaunch
public import DCH.Hull.ChartBucketRisePatchCascadeLoop
import Mathlib.Tactic

/-! Every iteration charges the split step while preserving the pending registration slots. -/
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


namespace Cascade
variable {lhs rhs : Tier (height+1)} {de : ℕ}
open Carry (Args)
open NavigationOverflow (sequence newCells)
open NavigationRepairFocus (prior following)
local notation "Entries" => Sentinels.Symbolic.RecordKeys.Store ℕ


variable {st : Entries} {site_ : Carry.Focus} {low high : Element} {ls rs : List Cell}
  {cell : Cell} {depth : ℕ}
variable {lo hi : ℕ} {sl sr : Entries} {other desc hdr : ℕ}

open Split.Log (Raw Region)
variable {ev : Sentinels.Symbolic.Event} {events : List Sentinels.Symbolic.Event}
    {tag : Point→ℕ}

variable {requested : List ℕ} {new_ : ℕ→ℕ} {hd₂ : ℕ}
def ReadyEnd (c post : Config) (m b : Fleet) (own source : Rows 6) (fb : Row) (layout_ : ℕ→Layout) (x : Leaf) (first : ℕ)
    (barrier : Finset ℕ) (trash : List ℕ) (height : ℕ) (finalTree : Tier (height+1))
    (v : Split.Log.Mem) (paid : ℕ) :=
  (Unresolved c fb x first first height finalTree (∅∪excluded c m barrier) trash [] v ∧
    protect trash (∅∪excluded c m barrier)⊆v.heap.keys ∧
    Pending post b source (visible v.heap trash (∅∪excluded c m barrier)) fb c.tag (v.reg 57)
      (growth c x first first (height+1) finalTree).events ∧
    paid=Carry.cost c x first first (height+1) finalTree) ∨
  (∃n t j remaining stack changed_ final_,
    Stock c m fb (clean v.heap trash) layout_ x first barrier n t j changed_ remaining stack height finalTree final_ ∧
    Resolved c fb x first j n t (remaining∪excluded c m barrier) trash stack v ∧
    Pending post b source (visible v.heap trash (remaining∪excluded c m barrier)) fb c.tag (v.reg 57)
      (growth c x first j (n+1) t).events ∧
    changed_∪remaining⊆own.keys ∧
    paid=Carry.cost c x first j (n+1) t)

theorem loop_registered
    (st_ : Origin c post m b own epoch)
    (road : Road c m fb own source layout_ x epoch.tree.fresh barrier n₀ origin j changed_ remaining stack height finalTree)
    (keep : Preserves (mask own changed_) (clean u.heap trash))
    (anchor : AnchorLive u trash marker_)
    (part : marker_∈barrier) (positive : 0<degree c.exponent)
    (live : protect trash (remaining∪excluded c m barrier)⊆u.heap.keys)
    (small : frame.keys⊆barrier) (held : Preserves frame u.heap)
    (inside : changed_∪remaining⊆own.keys)
    (desk : Desk post b epoch after u.heap)
    (queued : Pending post b source (visible u.heap trash (remaining∪excluded c m barrier)) fb c.tag (u.reg 57)
      (growth c x epoch.tree.fresh j (n₀+1) origin).events)
    (input : Result c fb x epoch.tree.fresh j n₀ origin (remaining∪excluded c m barrier)
      trash stack u (layout_ origin.1).descriptor) :
    ∃v time paid,loop.Runs u v time (u.size+time) ∧
      time+60000*Carry.cost c x epoch.tree.fresh j (n₀+1) origin≤60000*paid+1 ∧
      AnchorLive v trash marker_ ∧ Preserves frame v.heap ∧ Desk post b epoch after v.heap ∧
      ReadyEnd c post m b own source fb layout_ x epoch.tree.fresh barrier trash height finalTree v paid := by
  induction road generalizing u with
  | root =>
    rcases input with resolved|⟨unresolved,_⟩
    · exact ⟨u,1,_,(Routine.while_done (reg:=62) (body:=step) resolved.2.2).mono le_rfl
        (Nat.le_add_right ..),by omega,anchor,held,desk,Or.inr ⟨_,_,_,_,_,∅,∅,.root,resolved,queued,by simp,rfl⟩⟩
    have saved := unresolved
    obtain ⟨⟨_,_,_,_,_,_,out,_⟩,_,flag⟩ := unresolved
    have done : testStack.target u=some false := by
      simp [testStack,Comparison.target,flag,out.pending.end_,out.pending.zero,flagWord]
    exact ⟨u,1,_,(Routine.while_done (reg:=62) (body:=step) done).mono le_rfl (Nat.le_add_right ..),
      by omega,anchor,held,desk,Or.inl ⟨saved,live,queued,rfl⟩⟩
  | @up n parent j W R N fs height t final_ f p A src_ data early link panel regular rest ih =>
    rcases input with resolved|⟨unresolved,addr⟩
    · have stock := (Stock.up panel regular).promote keep
      exact ⟨u,1,_,(Routine.while_done (reg:=62) (body:=step) resolved.2.2).mono le_rfl
        (Nat.le_add_right ..),by omega,anchor,held,desk,Or.inr ⟨_,_,_,_,_,_,_,stock,resolved,queued,inside,rfl⟩⟩
    have more : testStack.target u=some true := by
      obtain ⟨⟨_,_,_,_,_,_,out,_⟩,_,flag⟩ := unresolved
      simp [testStack,Comparison.target,flag,out.pending.more,out.pending.zero,flagWord]
    obtain ⟨s,call,delta,safe,answer⟩ :=
      launch data link panel keep early rest.ceiling positive live addr unresolved.1
    have present := safe.anchor anchor (Finset.mem_union_right _ (Finset.mem_union_right _ part))
    obtain ⟨received,new_⟩ := launch_pending data link panel keep early rest.ceiling positive live addr
      unresolved.1 st_ desk queued call
    have inside' : edited W (layout_ parent.1) (c.page parent.1) ∪ N ⊆ own.keys := by
      apply Finset.Subset.trans _ inside
      refine Finset.union_subset (Finset.union_subset Finset.subset_union_left ?_)
        (panel.prior.trans Finset.subset_union_right)
      rw [←panel.current.page_]
      exact fun _ hit => Finset.mem_union_right _ (panel.covers (Finset.mem_insert_of_mem hit))
    have stay : Preserves frame s.heap := by
      intro i row rd
      apply safe.kept
      rw [←panel.current.page_]
      rw [(layout_ parent.1).outside _ _]
      · exact held _ _ rd
      · exact fun hit => Finset.disjoint_left.mp panel.clear
          (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit))
          (Finset.mem_union_right _ (Finset.mem_union_right _ (small (Finmap.mem_of_lookup_eq_some rd))))
    obtain ⟨v,time,paid,run,charge,out,stored,last,halt⟩ :=
      ih (safe.keep keep) present safe.live stay inside' received new_ answer
    change _ ≤60000*Carry.cost c x epoch.tree.fresh j (n+1+1) parent at delta
    have bound := call.output_size
    have all_ := Routine.while_step more call run
    exact ⟨v,_,paid,all_.mono le_rfl (by omega),by omega,out,stored,last,halt⟩


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
