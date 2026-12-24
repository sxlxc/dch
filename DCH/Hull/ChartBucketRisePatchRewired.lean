module

public import DCH.Hull.ChartBucketRisePatchDisplayArchive
import Mathlib.Tactic

/-! An in-place parent publication changes only the numeric root of a managed page. Both resident ports, the descriptor and the two metadata words survive. -/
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

structure Rewired (h k : Rows 6) (p : ℕ) : Prop where
  ports : ∃row v j,h.lookup p=some row ∧ k.lookup p=some v ∧
    v 0=.ptr j ∧ v 1=row 1 ∧ v 2=row 2 ∧ v 3=row 3 ∧ v 4=row 4 ∧ v 5=row 5

theorem Rewired.follow (one : Rewired h k p) (two : Rewired k q p) : Rewired h q p := by
  obtain ⟨_,_,_,rd,a,_,l,r,d,m,n⟩ := one.ports
  obtain ⟨_,_,_,b,hit,root,l',r',d',m',n'⟩ := two.ports
  obtain rfl := Option.some.inj (a.symm.trans b)
  exact ⟨_,_,_,rd,hit,root,l'.trans l,r'.trans r,d'.trans d,m'.trans m,n'.trans n⟩

def Tracks (c : Config) (m : Fleet) (h k : Rows 6) :=
  ∀i∈c.area m,k.lookup i=h.lookup i ∨ (∃j,c.active j ∧ c.page j=i) ∧ Rewired h k i

theorem Tracks.follow (one : Tracks c m h k) (two : Tracks c m k q) : Tracks c m h q := by
  intro i hi
  rcases one _ hi with first_|⟨live,change_⟩ <;> rcases two _ hi with second_|⟨seen,write_⟩
  · exact Or.inl (second_.trans first_)
  · refine Or.inr ⟨seen,?_⟩
    constructor
    rw [←first_]
    exact write_.ports
  · refine Or.inr ⟨live,?_⟩
    constructor
    rw [second_]
    exact change_.ports
  · exact Or.inr ⟨live,change_.follow write_⟩

theorem Panel.rewired
    (panel : Panel c c m fb h c.page x height parent a f_ pin_ A src_ changed_ remaining above)
    (prior_ : Mutation h (clean u.heap trash) changed_)
    (done : PublishedOne c c m fb u v trash stack c.page x height parent a f_ pin_ A slots base
      (key c c.page (height+1) child_)) :
    Rewired (clean u.heap trash) (clean v.heap trash) f_.page := by
  obtain ⟨j,read⟩ := panel.houses.face.page
  have before_ : (Arena.project (F:=4) (clean u.heap trash)).lookup f_.page=some (f_.row j) := by
    rw [Arena.project_lookup,prior_.outside _ (panel.protect _ List.mem_cons_self),←Arena.project_lookup]
    exact read
  obtain ⟨_,active,_,_⟩ := done.output
  obtain ⟨row,rd,eq⟩ := LeafPage.Numeric.physical before_
  obtain ⟨w,hit,same⟩ := LeafPage.Numeric.physical active.page.read
  have meta_ := congrFun done.effect.metadata f_.page
  simp only [Arena.metadata,rd,hit,Option.map_some,Option.getD_some] at meta_
  exact ⟨row,w,_,rd,hit,congrFun same 0,(congrFun same 1).trans (congrFun eq 1).symm,
    (congrFun same 2).trans (congrFun eq 2).symm,(congrFun same 3).trans (congrFun eq 3).symm,
    congrFun meta_ 0,congrFun meta_ 1⟩

theorem Panel.tracks
    (panel : Panel c c m fb h c.page x height parent a f_ pin_ A src_ changed_ remaining above)
    (prior_ : Mutation h (clean u.heap trash) changed_)
    (done : PublishedOne c c m fb u v trash stack c.page x height parent a f_ pin_ A slots base
      (key c c.page (height+1) child_))
    (active : c.active parent.1) :
    Tracks c m (clean u.heap trash) (clean v.heap trash) := by
  intro i hit
  by_cases eq : i=f_.page
  · subst i
    exact Or.inr ⟨⟨_,active,panel.page_.symm⟩,panel.rewired prior_ done⟩
  refine Or.inl (done.effect.outside i ?_)
  intro bad
  have mem := panel.houses.sub bad
  simp only [Finset.mem_insert,List.mem_toFinset] at mem
  have off : i≠a.header := by
    intro head
    have rep := done.reserved.physical.contents
    rw [head] at mem
    exact mem.elim rep.base.distinct.symm (fun h => h.elim rep.tip.external.1.symm rep.external.2.1)
  apply done.reserved.private_ _ hit eq off
  simp [Layout.mask]
  tauto

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
