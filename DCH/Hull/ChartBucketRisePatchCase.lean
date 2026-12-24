module

public import DCH.Hull.ChartBucketRisePatchPlateInstall
import Mathlib.Tactic

/-! Extract the exact mutable shell of a published page, including the historical endpoints and the permanent parent marker. The managed list is forced by its stored head. -/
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

theorem owned_identical {xs ys : List ℕ}
    (left : Owned h hd xs) (right : Owned k hd ys) (keep : Preserves h k) : xs=ys := by
  obtain ⟨row,rd,first⟩ := left.head
  obtain ⟨v,hit,second⟩ := right.head
  obtain rfl := Option.some.inj ((keep _ _ rd).symm.trans hit)
  have managed : Arena.Managed (F:=4) k xs := by
    apply NavigationRetirement.Managed.move left.managed
    intro i hi
    obtain ⟨r,read⟩ := Finmap.mem_iff.mp (left.managed.live (List.mem_toFinset.mpr hi))
    exact (keep _ _ read).trans read.symm
  exact thread_unique managed.thread right.managed.thread (first.symm.trans second)

theorem house
    (pub : NavigationPublishSplit.Published addr flags_ fb tag h reg a.descriptor a.header image n
      a.ordinary a.history st w)
    (enc : Encased addr flags_ fb tag base h a.header st) :
    ∃f p A,f.page=reg ∧ f.arity=st.arity ∧ Houses h a f p A ∧ Disjoint f.region A ∧
      f.side∈a.history ∧ Foot addr (Pin addr flags_ fb tag base) (Arena.project h) st.dir p A := by
  obtain ⟨side,lo,hi,p,A,ns,plate,pointer,owner,seen⟩ := enc.at_
  have rep := pub.resident
  have eq := owned_identical rep.nav owner (localKept _ _)
  subst ns
  have group : A⊆a.history.toFinset := by
    intro i hi
    exact seen (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)))
  have memS : side∈a.history := List.mem_toFinset.mp (seen (by simp [sideArea]))
  have memL : lo∈a.history := List.mem_toFinset.mp (seen (by simp [sideArea]))
  have memH : hi∈a.history := List.mem_toFinset.mp (seen (by simp [sideArea]))
  have nr := rep.external.1
  have nd := rep.tip.external.2.1
  have na := rep.external.2.1
  obtain ⟨descriptor,mk,dread,dptr,_,entry_⟩ := rep.tip.descriptor
  rw [NavigationPageArena.flat] at entry_
  rw [Arena.clearedRows_lookup] at entry_
  split at entry_
  · contradiction
  rename_i off
  simp only [List.mem_cons,not_or] at off
  have tip_ := NavigationSpliceRepack.projected (localKept h a.ordinary) _ _ entry_
  have away (i) (miss : i∉a.history) (j) (mem : j∈a.history) : i≠j := fun eq => miss (eq ▸ mem)
  have sep : Disjoint ({a.header,side,mk} : Finset ℕ) {reg,a.descriptor,lo,hi} := by
    simp only [Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
    simp [rep.base.distinct.symm,rep.tip.external.1.symm,
      away _ na _ memL,away _ na _ memH,(away _ nr _ memS).symm,(away _ nd _ memS).symm,plate.sep.1,
      plate.sep.2.1,off.1,off.2.1,away _ off.2.2.2 _ memL,away _ off.2.2.2 _ memH]
  let f : Shell := ⟨reg,a.descriptor,a.header,side,lo,hi,mk,st.arity,
    ⟨rep.tip.distinct.symm,away _ nr _ memL,away _ nr _ memH,away _ nd _ memL,away _ nd _ memH,plate.sep.2.2⟩,sep⟩
  have clean_ : Disjoint f.region A := by
    have outside (i) (miss : i∉a.history) : i∉A := fun mem => miss (List.mem_toFinset.mp (group mem))
    simp [Patch.Shell.region,Patch.Shell.mutable,Patch.Shell.anchors,f,Finset.disjoint_insert_left,
      Finset.disjoint_singleton_left,outside _ nr,outside _ nd,outside _ na,
      outside _ off.2.2.2,plate.fresh]
  obtain ⟨_,_,_,root,source,_,bound,_⟩ := pub.directory
  obtain ⟨_,page,field⟩ := rep.tip.field
  have read := LeafPage.data (localKept _ a.ordinary _ _ page)
  obtain ⟨_,hit,first,both⟩ := rep.base.ports
  obtain ⟨row,point,root_⟩ := source.entry
  obtain rfl := Option.some.inj (page.symm.trans hit)
  have page_ : row 1=.ptr a.header := (congrFun (Option.some.inj (point.symm.trans read)) 1).trans first
  have page₂ : row 2=.ptr a.header := (congrFun (Option.some.inj (point.symm.trans read)) 2).trans both
  have page₃ : row 3=.ptr a.descriptor := (congrFun (Option.some.inj (point.symm.trans read)) 3).trans field
  have pageRow : row=f.row root := by
    funext i;fin_cases i
    · exact root_
    · exact page_
    · exact page₂
    · exact page₃
  obtain ⟨_,e,pg,tag_,ref⟩ := bound.indexed _ List.mem_cons_self
  have same : e=a.descriptor := Word.ptr.inj (Carry.field_unique ⟨_,pg,tag_⟩ ⟨_,read,field⟩)
  subst e
  obtain ⟨l,r,i,rd,_⟩ := ref.read
  obtain ⟨v,live,mark⟩ := LeafPage.Numeric.physical rd
  have meq : i=mk := by
    have mw := congrFun mark 2
    obtain rfl := Option.some.inj (live.symm.trans (localKept _ a.ordinary _ _ dread))
    exact Word.ptr.inj (mw.symm.trans dptr)
  subst i
  refine ⟨f,p,A,rfl,rfl,⟨rfl,rfl,⟨⟨root,?_⟩,⟨l,r,rd⟩,pointer,plate.side_,plate.low,plate.high,tip_⟩,
    group,memL,memH⟩,clean_,memS,plate.floor⟩
  rw [←pageRow];exact point

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
