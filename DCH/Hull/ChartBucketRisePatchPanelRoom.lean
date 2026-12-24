module

public import DCH.Hull.ChartBucketRisePatchRoom
import Mathlib.Tactic

/-! Derive the physical singleton step from a repeatable layout and static separation of the adjacent subtrees. No post-edit heap or path records enter these hypotheses. -/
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

def envelope (a : Layout) (page mark : ℕ) :=
  Insert.insert mark (a.mask page).toFinset

theorem Houses.covers (shell : Houses h a f_ pin_ A) (side_ : f_.side∈a.history) :
    f_.region∪A⊆envelope a f_.page f_.mark := by
  have small : A⊆a.history.toFinset := shell.group
  have local_ (i) (mem : i∈a.history) : i∈envelope a f_.page f_.mark := by simp [envelope,Layout.mask,mem]
  refine Finset.union_subset ?_ (fun _ hit => local_ _ (List.mem_toFinset.mp (small hit)))
  simp [Patch.Shell.region,Patch.Shell.mutable,Patch.Shell.anchors,envelope,Layout.mask,
    Finset.insert_subset_iff,Finset.singleton_subset_iff,shell.desc,shell.header,shell.low,shell.high,side_]

def siblings (c : Config) (x : Leaf) (height : ℕ) (parent : Tier (height+2)) :=
  let f := namedFocus c c.page x (height+1) parent
  prior f.path++following f.path

def lowerSafe (c : Config) (fb : Row) (h : Rows 6) (x : Leaf) (height : ℕ)
    (parent : Tier (height+2)) (used : Finset ℕ) :=
  ∀e∈siblings c x height parent, Bounds id (Carry.slot (region h used)) fb c.tag (region h used) e

theorem Room.panel
    (data : Data c m h source fb first height parent a)
    (old : Room h fb c.tag (c.page parent.1) a (namedStore c c.page (height+1) parent))
    (mark : marker h a.descriptor=some (.ptr marker_))
    (away : Disjoint (envelope a (c.page parent.1) marker_) slice)
    (after : Disjoint (envelope a (c.page parent.1) marker_) above)
    (secondary : ∀i∈(m (c.page parent.1)).image.rows,i∉slice)
    (below : changed_⊆slice)
    (other : lowerSafe c fb h x height parent (envelope a (c.page parent.1) marker_∪above∪slice)) :
    let remaining := envelope a (c.page parent.1) marker_∪above
    ∃f p A src_,Panel c c m fb h c.page x height parent a f p A src_ changed_ remaining above ∧
      raised changed_ A f⊆slice∪(a.mask (c.page parent.1)).toFinset := by
  obtain ⟨f,p,A,page_,arity,held,side_,apart,lay⟩ := old
  have mk := Word.ptr.inj (Option.some.inj (held.mark.symm.trans mark))
  have cover := held.covers side_
  rw [mk,page_] at cover
  have off (i) (hi : i∈a.mask f.page) : i∉changed_ := by
    rw [page_] at hi
    exact fun bad => Finset.disjoint_left.mp away (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hi)) (below bad)
  refine ⟨f,p,A,Pin id (Carry.slot (Arena.project h)) fb c.tag (Arena.project h),⟨data.canonical _,
    page_,page_,arity,held,by rw [page_];exact data.stored,lay,apart,Finset.subset_union_right,
    cover.trans Finset.subset_union_left,after.mono_left cover,away.mono cover below,off,?_,?_⟩,?_⟩
  · rw [page_]
    exact fun i hi bad => secondary _ hi (below bad)
  · intro v arg pin hv borrowed
    let dir := namedStore c c.page (height+1) parent
    have named := Page.seek_named c.tag (location c.page (height+1)) x parent.2.dir []
    simp only [List.map_nil] at named
    have same : (dir.dir.seek (Key.named c.tag x) []).ret.1=namedFocus c c.page x (height+1) parent :=
      congrArg (fun u => u.ret.1) named
    let rest := envelope a (c.page parent.1) marker_∪above
    have mem : v∈siblings c x height parent := by
      rw [same] at arg
      exact arg
    have less : Kept (region h (rest∪slice)) (sheltered h changed_ rest) := by
      rw [sheltered,region,region,mask_union]
      exact Patch.loosen _ (Finset.union_subset_union (Finset.Subset.refl _) below)
    have back : Kept (sheltered h changed_ rest) (Arena.project h) :=
      fun i row rd => Patch.trim _ _ (Patch.trim _ _ rd)
    exact borrowed.restrict (Carry.to_slot ((other v mem).mono less)) (fun _ _ rd => rd) back
  · refine Finset.union_subset_union below (held.sub.trans ?_)
    rw [page_]
    intro i hi
    simp only [Finset.mem_insert,List.mem_toFinset] at hi
    simp only [List.mem_toFinset,Layout.mask,List.mem_cons,List.mem_append]
    tauto

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
