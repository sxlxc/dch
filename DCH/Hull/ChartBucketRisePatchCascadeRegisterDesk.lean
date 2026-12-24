module

public import DCH.Hull.ChartBucketRisePatchCascadeRegisterTwins
public import DCH.Hull.ChartBucketRisePatchFitCommit
import Mathlib.Tactic

/-! The original full pages keep their fleet slots after allocating the endpoint. A desk records the live registry and its back-pointers throughout the ascent. -/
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

structure Origin (c post : Config) (m b : Fleet) (own : Rows 6) (epoch : Epoch) : Prop where
  growth_ : Growth c post (epoch.tree.fresh+1)
  limit : ∀i,c.active i → i<epoch.tree.fresh
  apart : ∀i∈post.area b,i∉c.area m → i∉own.keys
  old_slot : ∀i∈post.pages,∀j,Held (Arena.project own) i 0 (.ptr j) → b i=m i
  image : images post b⊆images c m

structure Desk (post : Config) (b : Fleet) (epoch : Epoch) (source h : Rows 6) : Prop where
  valid : Detached post h b epoch
  public_ : Public post h
  linked : ∀i∈epoch.tree.root.nodes,LinkedHead post h i
  registry : ∀i∈BucketMemory.Native.storage post.registry,h.lookup i=source.lookup i
  image : ∀i∈images post b,h.lookup i=source.lookup i
  metadata : ∀i∈post.pages,higher h i=higher source i
  terminal : ∀i∈post.pages,∀row,h.lookup i=some row → row 0=.nil →
    h.lookup (b i).header=source.lookup (b i).header

theorem setup
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (state : Hierarchy c m own source epoch fb height nodeX ids layout_)
    (eq : before.heap=own ∪ frame)
    (old : Archive c own m epoch (frozen c m own) fb)
    (stable : Stream.Stable c own m epoch fb w) :
    Origin c post m b own epoch ∧ Desk post b epoch u.heap u.heap := by
  have prior : Detached post u.heap b epoch :=
    (detached start_.stage.old.index start_.stage.old.index.joint).restamp rfl
  refine ⟨⟨start_.stage.g,state.limit,start_.new_areas eq,?_,start_.image_le⟩,
    prior,start_.stage.pub,fun _ hit => start_.linked eq stable old hit,
    fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  obtain ⟨_,allocated⟩ := start_.enrolled
  obtain ⟨_,_,leaf,_,after_⟩ := allocated.fresh
  intro i hi j ptr
  rcases leaf.inventory i hi with prior|⟨_,v,hit,nil_⟩
  · exact prior.2
  obtain ⟨row,rd,link⟩ := ptr
  obtain ⟨r,read,same⟩ := LeafPage.Numeric.physical rd
  have port : r 0=.ptr j := (congrFun same 0).trans link
  have full := (start_.pass eq).2 _ _ read
  rw [start_.returned.heap] at full
  rw [after_] at hit
  obtain rfl := Option.some.inj (full.symm.trans hit)
  exact (Word.noConfusion (port.symm.trans nil_))

theorem Desk.flight
    (old : Desk post b epoch source h)
    (done : Flight post b epoch.db h k p)
    (leaf : ∀i∈post.pages,∀row,k.lookup i=some row → row 0=.nil →
      k.lookup (b i).header=source.lookup (b i).header) :
    Desk post b epoch source k := by
  have before : At (pause post) h b (detach epoch) := old.valid
  have current : Detached post k b epoch := by
    exact ⟨⟨⟨∅,rfl,fun _ _ rd => by simp at rd,by simp⟩,by simp [detach,Sentinels.Symbolic.Root.nodes]⟩,
      done.joint,before.aligned,before.valid,before.distinct,before.bound⟩
  exact ⟨current,done.public_,fun _ hit => done.linked (old.linked _ hit),
    fun _ hit => (done.registry _ hit).trans (old.registry _ hit),
    fun _ hit => (done.image _ hit).trans (old.image _ hit),
    fun _ hit => (done.metadata _ hit).trans (old.metadata _ hit),leaf⟩

theorem Desk.exchange
    (old : Desk post b epoch source h)
    (done : Exchange post b epoch.db h k p a) :
    Desk post b epoch source k := by
  have forward := done.flight
  apply old.flight forward
  intro i hi row rd nil_
  have ne : i≠p := by
    intro eq
    obtain ⟨j,_,hit,ptr⟩ := done.link
    rw [←eq] at hit
    obtain rfl := Option.some.inj ((LeafPage.data rd).symm.trans hit)
    cases nil_.symm.trans ptr
  have inside : i∈post.area b :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_self ..⟩)
  have off : i≠a.header := by
    rw [done.head]
    exact fun bad => Finset.disjoint_left.mp (old.valid.joint.fleet.apart i hi p done.active ne)
      (Finset.mem_insert_self ..) (bad.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  exact (forward.header _ hi ne).trans (old.terminal _ hi row ((done.same _ inside ne off).symm.trans rd) nil_)

theorem Desk.track
    (old : Desk post b epoch source h)
    (motion : Tracks post b h k) :
    Desk post b epoch source k := by
  have id_ : Flight post b epoch.db h h 0 :=
    ⟨old.valid.joint,old.public_,fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  apply old.flight (id_.follow motion)
  intro i hi row rd nil_
  have inside : i∈post.area b :=
    Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_self ..⟩)
  rw [motion.header old.valid.joint hi]
  rcases motion i inside with eq|⟨_,edit⟩
  · exact old.terminal _ hi row (eq.symm.trans rd) nil_
  obtain ⟨_,_,_,_,read,ptr,_⟩ := edit.ports
  obtain rfl := Option.some.inj (rd.symm.trans read)
  cases nil_.symm.trans ptr

theorem Desk.keep
    (old : Desk post b epoch source h)
    (saved : Preserves h k) :
    Desk post b epoch source k := by
  apply old.track
  apply Tracks.same
  intro i hit
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (old.valid.joint.live hit)
  exact (saved _ _ rd).trans rd.symm


end Cascade
end Ancestor
end ChildEdit
end Rise
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
