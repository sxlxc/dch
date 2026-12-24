module

public import DCH.Hull.ChartBucketRisePatchRewired
import Mathlib.Tactic

/-! Compose the protected page writes and transport them from the old resident set to the set that includes the newly allocated leaf. -/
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

theorem Returns.tracks {y : Tier (height+1)}
    (trace : Returns c c m fb h c.page x trash n₀ origin updated changed_ remaining stack u
      height finalTree y final_ v)
    (old : Layer c m own source epoch fb ids layout_ height finalTree)
    (before_ : Mutation h (clean u.heap trash) changed_) :
    Layer c m own source epoch fb ids layout_ n₀ origin ∧ Tracks c m (clean u.heap trash) (clean v.heap trash) := by
  induction trace with
  | root => exact ⟨old,fun _ _ => Or.inl rfl⟩
  | up panel done _ ih =>
    obtain ⟨layers,tracked⟩ := ih old (before_.next done.effect)
    rw [Layer] at layers
    exact ⟨(retrace (Sentinels.Symbolic.powers c.tag) x layers.2.2.2 []).1,
      (panel.tracks before_ done layers.2.2.1.active).follow tracked⟩

theorem Tracks.same (eq : ∀i∈c.area m,k.lookup i=h.lookup i) : Tracks c m h k :=
  fun i hi => Or.inl (eq i hi)

theorem Tracks.enlarge
    (old : Tracks c m h k) (growth_ : Growth c post n)
    (other : ∀i∈post.area b,i∉c.area m → k.lookup i=h.lookup i) :
    Tracks post b h k := by
  intro i hit
  by_cases mem : i∈c.area m
  · rcases old i mem with eq|⟨⟨j,active,addr⟩,step⟩
    · exact Or.inl eq
    exact Or.inr ⟨⟨j,(growth_.active j).mpr (Or.inr active),(growth_.address _ active).trans addr⟩,step⟩
  exact Or.inl (other _ hit mem)

theorem Begun.new_areas
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q)
    (eq : before.heap=own ∪ frame) :
    ∀j∈post.area b,j∉c.area m → j∉own.keys := by
  obtain ⟨_,allocated⟩ := start_.enrolled
  obtain ⟨_,_,leaf,_,_⟩ := allocated.fresh
  intro j hit out_ inside
  have mem : j∈(frozen c m mid.heap).keys := by
    rw [frozen,mask_keys]
    exact Finset.mem_sdiff.mpr ⟨Payload.kept (start_.pass eq).1 inside,out_⟩
  exact Finset.disjoint_left.mp start_.stage.old.apart (Payload.kept leaf.reads mem) hit

theorem Begun.frame_off
    (start_ : Begun c post m b own frame source epoch fb height nodeX ids layout_ x i before mid afterW extra u r q) :
    Disjoint (mask mid.heap own.keys).keys (post.area b) :=
  start_.stage.old.apart.mono_left (Payload.kept start_.stage.frame_.archive)

theorem Tracks.close
    (trace : Tracks post b (clean v.heap trash) (clean src.heap trash))
    (sub : trash.toFinset∪surround before frame⊆A) (apart : Disjoint A (post.area b))
    (done : Drained src dst trash (fresh before.heap)) :
    Tracks post b v.heap (mask dst.heap frame.keys) := by
  have off (j) (hj : j∈post.area b) : j∉trash.toFinset ∧ j≠fresh before.heap ∧ j∉frame.keys := by
    have := Finset.disjoint_right.mp (apart.mono_left sub) hj
    simpa only [surround,Finset.mem_union,Finset.mem_insert,not_or] using this
  refine Tracks.follow (Tracks.same ?_) (trace.follow (Tracks.same ?_))
  · intro j hj
    exact lookup_mask _ (off j hj).1
  · intro j hj
    rw [lookup_mask _ (off j hj).2.2,done.heap,Finmap.lookup_erase_ne (off j hj).2.1]

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
