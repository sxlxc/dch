module

public import DCH.Hull.ChartBucketRisePatchScreenPartition
import Mathlib.Tactic

/-! Split the child stream at the measured degree and retain all directory reads. -/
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

open NavigationRepack (Resident)
open NavigationPublishSplit (Published available)
open NavigationBuildMachine (Bounds)
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open Shield (More marker Visible)
open NavigationSpliceRepack (hide localKept)
open NavigationChildren (start)
open Incremental.ResidentBase (Image emptyImage)
open Merger.Physical.BridgeCode
variable {α : Type} {addr token : α→ℕ} {tag : Point→ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}
    {image : Image} {reg : ℕ} {item₁ item₂ : Item α}
    {A' B : Finset ℕ} {base : Rows 4}

theorem degree_screen {α : Type} (child slot : α→ℕ) (s : NavigationPublishSplit.Mem) (r d a : ℕ)
    (cs : List Cell) (entries : List (Sentinels.Symbolic.RecordKeys.Item α)) (left right : Sentinels.Symbolic.RecordKeys.Item α) (g atRight : ℕ)
    (ord nav : List ℕ) {v n fb tag i j}
    (resident : NavigationRepack.Resident (externalHeap s.heap cs) r d a v n ord nav)
    (spine : Spine s.heap cs) (head : ∃ row,s.heap.lookup d=some row ∧ row 4=NavigationChildren.start cs)
    (dest : s.reg 45=.ptr r) (degree : s.reg 26=.scalar (g:ℝ)) (rc : s.reg 48=.scalar (atRight:ℝ))
    (positive : 0<g) (interior : g<entries.length)
    (ltip : Ref child (NavigationPublishSplit.available (externalHeap s.heap cs) r d a ord (More A nav)) (.tip left) i)
    (rtip : Ref child (NavigationPublishSplit.available (externalHeap s.heap cs) r d a ord (More A nav)) (.tip right) j)
    (refs : List.Forall₂ (fun z e => Ref child (NavigationPublishSplit.available (externalHeap s.heap cs) r d a ord (More A nav))
      (.tip e) z.descriptor) cs entries)
    (bounds : ∀e∈entries,NavigationBuildMachine.Bounds child slot fb tag (NavigationPublishSplit.available (externalHeap s.heap cs) r d a ord (More A nav)) e)
    (safe : A⊆(spare (externalHeap s.heap cs) r d a ord nav).keys)
    (free : ∀i,marker s.heap d=some (.ptr i) → i∉A) :
    let sl := (Sentinels.Symbolic.RecordKeys.Store.pack left (entries.take g) g).ret
    let sr := (Sentinels.Symbolic.RecordKeys.Store.pack right (entries.drop g) atRight).ret
    ∃t q e time peak,NavigationPartition.program.Runs s t time peak ∧
      t.reg 1=.ptr d ∧ t.reg 2=.ptr e ∧ t.reg 47=.ptr r ∧ t.reg 45=.ptr q ∧
      ScreenPair child slot t.heap fb tag (A∪(cells (cs.drop g)).toFinset) (A∪(cells (cs.take g)).toFinset) r d q e sl sr := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g≠0)
  have inside : k<cs.length := refs.length_eq ▸ (by omega : k<entries.length)
  let pre := cs.take k
  let c := cs[k]
  let tail := cs.drop (k+1)
  have cut : cs.take (k+1)=pre++[c] := List.take_succ_eq_append_getElem inside
  have restore : pre++c::tail=cs := by
    change cs.take k++cs[k]::cs.drop (k+1)=cs
    rw [←List.drop_eq_getElem_cons inside,List.take_append_drop]
  have len : pre.length=k := by simp [pre,Nat.le_of_lt inside]
  have ln : entries.take (k+1)≠[] := by intro h;have := congrArg List.length h;simp [List.length_take,Nat.min_eq_left (Nat.le_of_lt interior)] at this
  have rn : entries.drop (k+1)≠[] := by intro h;have := congrArg List.length h;simp at this;omega
  have leftRefs := List.forall₂_take (k+1) refs
  rw [cut] at leftRefs
  have packed := partition_screen child slot s r d a pre c tail left right (entries.take (k+1)) (entries.drop (k+1)) atRight ord nav
    (restore ▸ resident) (restore ▸ spine) (restore ▸ head) dest (len ▸ degree) rc ln rn (restore ▸ ltip) (restore ▸ rtip)
    (restore ▸ leftRefs) (restore ▸ List.forall₂_drop (k+1) refs) (fun e mem => restore ▸ bounds e (by simpa using mem)) (restore ▸ safe) free
  rw [len,←cut] at packed
  exact packed

end Ancestor

end ChildEdit

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
