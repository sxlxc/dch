module

public import DCH.Hull.ChartBucketRisePatchSeedPair
import Mathlib.Tactic

/-! Build the protected hierarchy directly from the split run and its registration receipt. -/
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


variable (all_ : Installed c post P epoch fb x z o a r u v dst b b' source q frame l k' j p d hd
    ord nav ord' nav' names)

variable {mk : ℕ}

theorem establish {left right : Parent}
    (root_ : epoch.tree.root=.live 2 (Sentinels.Symbolic.pair i left right)) (ptr : c.root=.ptr (c.page i))
    (extent : epoch.tree.extents i=Sentinels.Symbolic.self 2 (Sentinels.Symbolic.pair i left right))
    (lo : i≠left.1) (hi : i≠right.1) (ne : left.1≠right.1) (lc : Checked c epoch left)
    (rc : Checked c epoch right) (data : Crown c m h source fb i left right L R T)
    (support : PairSupport c m h source fb i left right T L R mk) :
    Accessible c m h source epoch fb 1 (Sentinels.Symbolic.pair i left right)
      {i,left.1,right.1} (front i left T L R) := by
  have x : front i left T L R i=T := by simp [front]
  have y : front i left T L R left.1=L := by simp [front,lo.symm]
  have z : front i left T L R right.1=R := by simp [front,hi.symm,ne.symm]
  have live := lc.limit
  have parent_ := on_pair data (live _ data.children.first.active) (live _ data.children.second.active)
  refine ⟨⟨root_,ptr,?_,?_,lc.limit,data.pub⟩,support.usable lo hi ne⟩
  · rw [Layer]
    refine ⟨Finset.mem_insert_self ..,extent,?_,.link (.tip (t:=left) ?_) (.tip (t:=right) ?_)⟩
    · change Data _ _ _ _ _ _ _ _ (front i left T L R i)
      rw [x];exact parent_
    · rw [Layer,y]
      exact ⟨by simp,lc,data.children.first⟩
    · rw [Layer,z]
      exact ⟨by simp,rc,data.children.second⟩
  · intro j hj p hp diff v mem other
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj hp
    rcases hj with rfl'|rfl'|rfl' <;> rcases hp with eq|eq|eq <;>
      rw [rfl',eq] at diff <;> try exact diff rfl
    all_goals
      rw [rfl'] at mem
      rw [eq] at other
      simp only [x,y,z] at mem other
      first
      | exact data.first _ mem other
      | exact data.first _ other mem
      | exact data.second _ mem other
      | exact data.second _ other mem
      | exact data.children.apart _ mem other
      | exact data.children.apart _ other mem


include all_

theorem pair_support
    (seed_ : Seeded post epoch fb z l k' p names dst (frame.keys∪images post b))
    (ptr : u.reg 45=.ptr (c.page z.1)) (count : u.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (rightCount : u.reg 48=.scalar ((z.2.arity+1-degree c.exponent:ℕ):ℝ))
    (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent)
    {time peak} (exec : Rise.divide.Runs u v time peak) :
    let L := ChildEdit.first a r epoch j (degree c.exponent) ord nav
    let R := second a r epoch j (degree c.exponent) d hd ord' nav'
    ∃mk,PairSupport P b' (mask dst.heap frame.keys) source fb epoch.tree.fresh
      (z.1,l) (epoch.tree.fresh+2,k') (platform names z) L R mk := by
  have st := all_.st
  have guard_ : Guard c post epoch fb x z o a r u (frame.keys∪images post b) :=
    ⟨all_.inside,all_.guarded.wired,fun i hit bad => (Finset.mem_union.mp bad).elim
      (all_.intact.tip i hit) (st.tip i hit)⟩
  have both := divide_cross st.prep st.contents guard_ ptr count rightCount pos full cached exec all_.made
  obtain ⟨mk,region_⟩ := shelter all_ seed_
  obtain ⟨⟨lhs,low⟩,⟨rhs,high⟩⟩ := separate_both all_ cached full pos region_.fresh region_.live
  obtain ⟨first_,second_⟩ := cross_both all_ region_.fresh both
  exact ⟨mk,region_.room,region_.here,by rw [all_.ln.main.1,all_.ln.main.2];rfl,
    lhs,rhs,low,high,first_,second_⟩

theorem established
    (seed_ : Seeded post epoch fb z l k' p names dst (frame.keys∪images post b))
    (ptr : u.reg 45=.ptr (c.page z.1)) (count : u.reg 26=.scalar ((degree c.exponent:ℕ):ℝ))
    (rightCount : u.reg 48=.scalar ((z.2.arity+1-degree c.exponent:ℕ):ℝ))
    (cached : Cached epoch.tree.extents 1 z)
    (full : 2*degree c.exponent≤z.2.arity) (pos : 0<degree c.exponent)
    {time peak} (exec : Rise.divide.Runs u v time peak)
    (tab : Table c h source fb z a)
    (finite : ∀i,c.active i → i<epoch.tree.fresh) (root_ : epoch.tree.root=.live 1 z)
    (fresh : (site c x z).entry.data.1≠epoch.tree.fresh+1)
    (dec : order c x 1 z=o) (miss : o≠.eq) (rate : post.exponent=c.exponent) :
    ∃t ids layout_,Accessible P b' (mask dst.heap frame.keys) source (Split.staged P epoch x) fb 1 t ids layout_ := by
  obtain ⟨_,support⟩ := pair_support all_ seed_ ptr count rightCount cached full pos exec
  have older := all_.ln.earlier
  have limit (i) (hi : P.active i) : i<epoch.tree.fresh+3 := by
    rw [all_.ln.active,all_.st.g.active] at hi
    rcases hi with rfl|rfl|rfl|old
    · omega
    · omega
    · omega
    · have := finite i old;omega
  obtain ⟨left,right⟩ := checks tab cached finite older full all_.made.outcome limit
  rw [(all_.staged root_ cached fresh dec miss rate).1]
  refine ⟨_,_,_,establish rfl all_.root_ ?_ older.ne' ?_ ?_ left right (crown all_ cached full pos) support⟩
  · exact Function.update_self ..
  · change epoch.tree.fresh≠epoch.tree.fresh+2;omega
  · change z.1≠epoch.tree.fresh+2;omega

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
