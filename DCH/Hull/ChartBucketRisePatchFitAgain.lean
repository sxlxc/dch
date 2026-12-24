module

public import DCH.Hull.ChartBucketRisePatchFitRevised
import Mathlib.Tactic

/-! The identical insertion call restores its entire editable representation, including the read masks for the next update. -/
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

structure ReadyAgain (c post : Config) (m b : Fleet) (own frame source : Rows 6) (epoch : Epoch)
    (fb : Row) (height : ℕ) (t y : Tier (height+1)) (ids : Finset ℕ) (layout_ : ℕ→Layout)
    (marks : ℕ→ℕ) (x : Leaf) (dst : Split.Log.Mem) : Prop where
  symbolic : SymbolicFit c epoch x height t y
  current :
    let z := bottom c x height t
    let cfg := reopen post y.1
    let k := mask dst.heap frame.keys
    let out := Split.inserted c epoch x
    ∃a w,StoredTree cfg b k source out fb ids (Function.update layout_ z.1 a) marks height y ∧
      Reopened cfg b k source out fb w ∧
      Display cfg b (mask k (images cfg b)) fb (height+1) y w
  growth_ : Expanded c post m b own (mask dst.heap frame.keys) epoch.tree.fresh epoch.db
  root_ : dst.reg 45=.ptr (post.page y.1)
  log : dst.reg 57=.nil

theorem StoredTree.refit {time cap : ℕ}
    (tree_ : StoredTree c m own source epoch fb ids layout_ marks height nodeX)
    (eq : before.heap=own ∪ frame) (dis : own.Disjoint frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w)
    (logical : Packet.Current c epoch)
    (degree_ : before.reg (ξ 26)=.scalar ((degree c.exponent:ℕ):ℝ))
    (keys : Preserves source (frozen c m own))
    (input : SideAt fb c.tag source i (.key (Key.named c.tag x)))
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (run : ascend.Runs u dst time cap)
    (made : FitReturn c post m b own frame source epoch fb height nodeX yT layout_ x before mid r u dst
      (ancestors c layout_ marks x height nodeX ∅)) :
    ReadyAgain c post m b own frame source epoch fb height nodeX yT ids layout_ marks x dst := by
  let z := bottom c x height nodeX
  let A := footprintAt c layout_ marks x height nodeX ∅
  let k := mask dst.heap frame.keys
  let out := Split.inserted c epoch x
  let state := tree_.ready
  obtain ⟨plan,quiet,resting⟩ := tree_.plan old stable logical eq dis x
  have shape := tree_.owned old stable logical
  have initial := made.commit start_ state eq degree_ old stable keys input plan.agenda.apart
  have ext := start_.expanded eq initial.flight
  have done : InPlace c post m b own source epoch fb height nodeX yT layout_ x u.heap k := by
    obtain ⟨l,r',j,ord,nav,side,chosen,tab,view_,walk⟩ := initial.pointer
    exact ⟨initial.flight,initial.links,ext,l,r',j,ord,nav,side,chosen,tab,view_,(walk.rebase state.layers ext).2⟩
  have symbolic := made.symbolic start_ state
  have info := SymbolicPath.snapshot made start_ state logical
  obtain ⟨side,shown⟩ := done.show_tree made state eq dis old logical quiet
  obtain ⟨index,stable_,key_,atRoot,log,member⟩ :=
    done.archive made start_ state logical tree_.active shown
  have unchanged := made.sealed run start_ state eq dis degree_ plan tree_.zones
  obtain ⟨v,l,_,_,call,_,_,edit,_,later,walk⟩ := made.restored
  obtain ⟨a,change_⟩ := revised shape tree_.zones start_ eq dis done made unchanged rfl call edit later
    state old stable keys input
  have level : (epoch.tree.extents z.1).height=1 := by rw [start_.checked.extent];rfl
  have clear : Leeway c ids layout_ marks x A height nodeX :=
    shape.space_ tree_.zones ⟨Finset.empty_subset _,by simp⟩ x
  have blocked : c.page z.1∈A :=
    Finset.mem_union_left _ (List.mem_toFinset.mpr List.mem_cons_self)
  have local_ := (walk.reconnect shape clear change_.ownership ext old.index.joint change_.design
    level blocked (made.reclaimed.subheap eq dis)).2.2 change_.built
  have saved := FrozenBranch.of_fit done made eq dis symbolic info
  have prior_ : BeforePath c m own (mask own A) source epoch fb ids layout_ x height nodeX :=
    ⟨shape.clean,state.layers,resting⟩
  obtain ⟨_,cached,up⟩ := walk.relayer prior_ saved level info.cached a
  have tab := change_.tab
  have fresh : AfterPath c post b own k source out fb ids layout_ z.1 a 0 (z.1,l) := by
    rw [AfterPath,Layer,tree_.zones.inventory_eq]
    dsimp only
    rw [Function.update_self]
    exact ⟨(shape.bottom_input x).1,check tab.table cached info.limit,tab⟩
  have live := Layer.reopen_at (up fresh) yT.1
  rw [tree_.zones.inventory_eq] at live
  have masks : Masks post ids (Function.update layout_ z.1 a) := by
    intro i hi d hd ne p hit bad
    exact Finset.disjoint_left.mp (change_.design.split i hi d hd ne)
      (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hit)) (Finset.mem_insert_of_mem (List.mem_toFinset.mpr bad))
  exact ⟨symbolic,⟨a,side,⟨⟨info.root_,rfl,live,masks,info.limit,done.flight.public_⟩,
    change_.design.reopen_at _,(local_.reopen_at _).standing,member⟩,⟨index,stable_,key_,member⟩,
    shown.reopen_at _⟩,ext,atRoot,log⟩

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
