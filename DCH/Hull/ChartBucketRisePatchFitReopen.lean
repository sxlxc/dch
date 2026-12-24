module

public import DCH.Hull.ChartBucketRisePatchFitSiblings
import Mathlib.Tactic

/-! Every unmodified directory survives reclamation on its projected old subheap. Reassemble all pages on the new heap. -/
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

theorem Reclaimed.subheap
    (made : Reclaimed c own frame source epoch x z layout_ remaining before.heap h)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame) :
    Preserves (mask own (touched c layout_ z remaining)) (mask h frame.keys) := by
  intro i row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i off
  rw [lookup_mask _ (dis _ (Finmap.mem_of_lookup_eq_some rd))]
  apply made.pass
  rw [lookup_mask _ off,eq]
  exact First.retain _ _ _ _ rd

def Quiet (c : Config) (m : Fleet) (h : Rows 6) (fb : Row) (x : Leaf)
    (layout_ : ℕ→Layout) (height : ℕ) (t : Tier (height+1)) (remaining : Finset ℕ) :=
  let used := touched c layout_ (bottom c x height t) remaining
  Bypassed c m (mask h (used∪images c m)) fb x height t

theorem InPlace.show_tree
    (done : InPlace c post m b own source epoch fb height nodeX yT layout_ x u.heap (mask dst.heap frame.keys))
    (made : FitReturn c post m b own frame source epoch fb height nodeX yT layout_ x before mid r u dst remaining)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (logical : Packet.Current c epoch)
    (quiet : Quiet c m own fb x layout_ height nodeX remaining) :
    ∃w,Display post b (mask (mask dst.heap frame.keys) (images post b)) fb (height+1) yT w := by
  let k := mask dst.heap frame.keys
  let used := touched c layout_ (bottom c x height nodeX) remaining
  have pass : Preserves (mask own (used∪images c m)) (mask k (images post b)) :=
    mask_both (made.reclaimed.subheap eq dis) (Finset.union_subset_union (Finset.Subset.refl _) done.expansion.image)
  have earlier := fleet_headers (c:=c) old.index.joint (mask_keep _ (used∪images c m))
  have later := fleet_headers (c:=post) done.flight.joint (mask_keep _ (images post b))
  have safe := Bypassed.move quiet earlier later done.expansion.growth_ pass
  have unique := SymbolicPath.unique logical
  have free : epoch.tree.fresh+1∉epoch.tree.root.nodes :=
    fun hit => Nat.not_lt_of_ge (Nat.le_succ _) (older_node logical _ hit)
  have linked := done.links
  rw [state.root_,Sentinels.Symbolic.Root.nodes] at unique free linked
  have along : OnPath post b k epoch fb x height nodeX := by
    refine ⟨⟨state.layers.cached,unique,free⟩,?_,safe⟩
    intro i hi
    obtain ⟨active,v,rd,back⟩ := linked _ hi
    have member := done.flight.joint.allocated _ active
    have off : post.page i∉images post b := fun bad => (images_off done.flight.joint bad member).1 rfl
    exact ⟨active,v,(lookup_mask _ off).trans rd,back⟩
  obtain ⟨_,_,_,_,_,_,_,_,taken,walk⟩ := done.pointer
  exact (walk.display along).2 _ taken

structure Reopened (c : Config) (m : Fleet) (h source : Rows 6) (epoch : Epoch)
    (fb : Row) (w : Word) : Prop where
  archive : Archive c h m epoch (frozen c m h) fb
  stable : Stream.Stable c h m epoch fb w
  keys : Preserves source (frozen c m h)
  members : ∀i,c.active i → i∈epoch.tree.root.nodes

theorem ReturnedFit.reopened
    (fit_ : ReturnedFit c m own frame source epoch fb height nodeX ids layout_ x i before extra remaining dst')
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (agenda : Agenda c m own source epoch fb height nodeX ids layout_ x remaining)
    (logical : Packet.Current c epoch)
    (all_ : ∀i,c.active i → i∈epoch.tree.root.nodes)
    (quiet : Quiet c m own fb x layout_ height nodeX remaining) :
    ∃post b mid afterW r q u y w',
      let actual := RegisterMap.gather Up.mapRegs dst'
      let k := mask dst'.heap frame.keys
      Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q ∧
      FitReturn c post m b own frame source epoch fb height nodeX y layout_ x before mid r u actual remaining ∧
      InPlace c post m b own source epoch fb height nodeX y layout_ x u.heap k ∧
      Snapshot post epoch (Split.inserted c epoch x) height y ∧
      Display post b (mask k (images post b)) fb (height+1) y w' ∧
      Reopened (reopen post y.1) b k source (Split.inserted c epoch x) fb w' ∧
      actual.reg 45=.ptr (post.page y.1) ∧ actual.reg 57=.nil := by
  obtain ⟨post,b,mid,afterW,r,q,u,y,start_,made,data⟩ :=
    fit_.exported state eq degree_ old stable keys input agenda
  obtain ⟨w',shown⟩ := data.show_tree made state eq dis old logical quiet
  obtain ⟨index,stable_,key_,atRoot,log,member⟩ :=
    data.archive made start_ state logical all_ shown
  exact ⟨post,b,mid,afterW,r,q,u,y,w',start_,made,data,SymbolicPath.snapshot made start_ state logical,
    shown,⟨index,stable_,key_,member⟩,atRoot,log⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
