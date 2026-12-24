module

public import DCH.Hull.ChartBucketRisePack
import Mathlib.Tactic

/-! Allocate the new sibling of an overflowing page. Its terminal cell
and all directory rows are fresh, even relative to the caller frame. -/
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


theorem install (s : PairPage.Mem) (fallback : Sentinels.Symbolic.RecordKeys.Item α)
    (xs : List (Sentinels.Symbolic.RecordKeys.Item α)) (arity : ℕ) {i : ℕ}
    (head : s.reg 17=w) (count : s.reg 40=.scalar (arity:ℝ)) (ne : xs≠[])
    (tip : Ref addr (Arena.project (mask s.heap A)) (.tip fallback) i)
    (stream : Forest addr (Arena.project (mask s.heap A)) w (xs.map Sentinels.Symbolic.RecordKeys.Page.tip))
    (bounds : ∀e∈xs,NavigationBuildMachine.Bounds addr slot_ fb tag (Arena.project (mask s.heap A)) e)
    (live : A⊆s.heap.keys) :
    let st := (Sentinels.Symbolic.RecordKeys.Store.pack fallback xs arity).ret
    let N := NavigationTraversal.count st.dir
    ∃ u r d a ord nav,NavigationInstall.program.Runs s u
        (18*(600*xs.length+14)+18*(236*N+117)+88) (s.size+10+12*xs.length+6*N) ∧
      u.reg 45=.ptr r ∧ Published addr slot_ fb tag u.heap r d a emptyImage 0 ord nav st w ∧
      Visible addr slot_ fb tag u.heap r a st A ∧
      ord.length≤1+12*xs.length ∧ nav.length≤4+6*N ∧
      u.size=s.size+4+ord.length+nav.length ∧
      Preserves s.heap (spare u.heap r d a ord nav) ∧
      Shield.Numeric u.heap d A ∧
      ∀i,marker u.heap d=some (.ptr i) → i∉s.heap.keys := by
  let st := (Sentinels.Symbolic.RecordKeys.Store.pack fallback xs arity).ret
  let N := NavigationTraversal.count st.dir
  obtain ⟨t,r,d,a,term,mk,size,seed,res,desc,_,arity_,hd,link,_,keys,old,fresh,_⟩ :=
    NavigationResidentCreate.create_runs s w head
  have full : Preserves s.heap (spare t.heap r d a [] []) := by
    intro j row rd
    have hit := Finmap.mem_of_lookup_eq_some rd
    have nr : j≠r := fun eq => fresh r (by simp) (eq ▸ hit)
    have nd : j≠d := fun eq => fresh d (by simp) (eq ▸ hit)
    have na : j≠a := fun eq => fresh a (by simp) (eq ▸ hit)
    simp [spare,Arena.clearedRows_lookup,nr,nd,na,old j hit,rd]
  have inherited : Kept (Arena.project (mask s.heap A))
      (NavigationPublishSplit.available t.heap r d a [] (More A [])) := by
    rw [←protected_project]
    exact projected (hide full A.toList)
  have safe : A⊆(Arena.clearedRows t.heap []).keys := by
    intro j hj
    rw [NavigationProtectedRefresh.cleared_keys,keys]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (live hj)))),by simp⟩
  obtain ⟨u,ol,nl,run,ptr,rep,vis,olen,nlen,sz,fix,_,mark,num⟩ :=
    repack t fallback xs arity seed link res hd (arity_.trans count) ne
      (tip.mono inherited) (stream.mono inherited) (fun e mem => (bounds e mem).mono inherited) safe
  have whole := Routine.seq_runs 0 mk run
  refine ⟨u,r,d,a,ol,nl,whole.mono ?_ ?_,ptr,rep,vis,olen,nlen,?_,?_,num,?_⟩
  · change 30+1+(4*0+18*(600*xs.length+14)+4*0+18*(236*N+117)+57)≤18*(600*xs.length+14)+18*(236*N+117)+88
    omega
  · change max (s.size+4) (max t.size (t.size-0+1+12*xs.length+5+6*N))≤s.size+10+12*xs.length+6*N
    omega
  · simp only [List.length_nil,Nat.add_zero] at sz
    omega
  · rw [fix]
    exact full
  · exact fun i hit => Shield.terminal mk head desc i (mark.symm.trans hit)

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
