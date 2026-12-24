module

public import DCH.Hull.ChartBucketRisePartition
import Mathlib.Tactic

/-! Program split point determined by the physical degree count. -/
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
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open NavigationBuildMachine (Bounds)
open NavigationCommit (core)
variable {α : Type} {addr slot_ : α→ℕ} {tag : Point→ℕ}
    {xx yy : Sentinels.Symbolic.RecordKeys.Item α}

open NavigationPublishSplit (Published work footprint)
open NavigationSpliceRepack (projected hide)
open Incremental.ResidentBase (Image emptyImage)
open Shield (More marker Visible)
open NavigationCommit (higher)
open BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open NavigationChildren (start RowsAt)
open NavigationPublishSplit (Mem Code)

theorem at_degree_runs {α : Type} (child slot : α→ℕ) (s : NavigationPublishSplit.Mem) (r d a : ℕ)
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
    (safe : A⊆(spare (externalHeap s.heap cs) r d a ord nav).keys) :
    let sl := (Sentinels.Symbolic.RecordKeys.Store.pack left (entries.take g) g).ret
    let sr := (Sentinels.Symbolic.RecordKeys.Store.pack right (entries.drop g) atRight).ret
    let Nl := NavigationTraversal.count sl.dir
    let Nr := NavigationTraversal.count sr.dir
    ∃ t q e b ol nl or_ nr,NavigationPartition.program.Runs s t (6*g+4*(ord.length+nav.length)+NavigationPublishSplit.work (entries.take g).length Nl+NavigationPublishSplit.work (entries.drop g).length Nr+196)
        (s.size+17+footprint (entries.take g).length Nl+footprint (entries.drop g).length Nr) ∧
      t.reg 1=.ptr d ∧ t.reg 2=.ptr e ∧ t.reg 47=.ptr r ∧ t.reg 45=.ptr q ∧ q≠r ∧
      Twins child slot fb tag (spare (externalHeap s.heap cs) r d a ord nav) t.heap A
        r d a q e b v n ol nl or_ nr sl sr (NavigationChildren.start (cs.take g)) (NavigationChildren.start (cs.drop g)) ∧
      Spine t.heap (cs.take g) ∧ Spine t.heap (cs.drop g) ∧
      (∀j∈cells cs,j∈(spare (spare t.heap q e b or_ nr) r d a ol nl).keys) ∧
      ol.length≤1+12*(entries.take g).length ∧ or_.length≤1+12*(entries.drop g).length ∧ nl.length≤4+6*Nl ∧ nr.length≤4+6*Nr ∧
      t.size+ord.length+nav.length=s.size+4+ol.length+nl.length+or_.length+nr.length ∧
      higher t.heap r=higher s.heap r ∧ marker t.heap d=marker s.heap d := by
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
  have packed := partition_runs child slot s r d a pre c tail left right (entries.take (k+1)) (entries.drop (k+1)) atRight ord nav
    (restore ▸ resident) (restore ▸ spine) (restore ▸ head) dest (len ▸ degree) rc ln rn (restore ▸ ltip) (restore ▸ rtip)
    (restore ▸ leftRefs) (restore ▸ List.forall₂_drop (k+1) refs) (fun e mem => restore ▸ bounds e (by simpa using mem)) (restore ▸ safe)
  rw [len,restore,←cut] at packed
  obtain ⟨t,q,e,b,ol,nl,or_,nr,run,rest⟩ := packed
  exact ⟨t,q,e,b,ol,nl,or_,nr,run.mono (by simp only [Nat.succ_eq_add_one];omega) le_rfl,rest⟩


end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
