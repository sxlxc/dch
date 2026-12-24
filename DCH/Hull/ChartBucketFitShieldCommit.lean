module

public import DCH.Hull.ChartBucketFitShieldRenew
import Mathlib.Tactic

/-! The ordinary root selected by the repoint script is exactly the
pointer stored at field two of the packed descriptor. Its protected
query tree and all protected terminal bounds therefore feed renewal. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Shield
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys
open BTree.Addressed.DirectoryMachine (Stored)
open PageEditMachine (Kept Ref)
open PageCollectMachine (items Indexed)
open NavigationCommit (ParentTip core)
open NavigationRepack (Resident)
open NavigationRenewal (Source sourceRows)
open NavigationRetirement (Owned Foreign)
open NavigationSpliceRepack (localKept hide projected)
open HierarchySeekMachine (Held)
open PairPage (mask mask_lookup)
open scoped Classical
variable {α : Type} {child childSlot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {r a root d side lo hi : ℕ} {old : List ℕ} {h k : Rows 6} {A : Finset ℕ}
    {st : Sentinels.Symbolic.RecordKeys.Store α}

open Merger.Physical.BridgeCode (Script Atom ops)
open NavigationCommit (repoint)

theorem relax (h : Rows 6) (r d a) (old : List ℕ) (A : Finset ℕ) :
    Kept (core h r d a (More A old)) (core h r d a old) := by
  rw [NavigationPageArena.flat,NavigationPageArena.flat]
  exact narrower A (r::d::a::old)

theorem after (frame : ∀i,i≠r → i≠d → k.lookup i=h.lookup i) (a) (old : List ℕ) :
    Kept (core h r d a old) (sourceRows k a old) := by
  intro i row rd
  rw [core,Arena.clearedRows_lookup] at rd
  split at rd
  · contradiction
  rename_i ne
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
  simpa only [sourceRows,Arena.clearedRows_lookup,Arena.project_lookup,frame _ ne.1 ne.2] using rd

theorem fields {s t : NavigationCommit.Mem} {new image}
    (dest : s.reg 45=.ptr r) (ptr : s.reg 0=.ptr new)
    (tip : ParentTip s.heap r d a old image)
    (run : (repoint.code 0).Runs s t 14 s.size)
    (stored : Held (Arena.project t.heap) r 0 (.ptr root))
    (page : Ref child (core s.heap r d a (More A old)) st.dir new) :
    Ordinary child (core s.heap r d a (More A old)) st root := by
  obtain ⟨lo,hi,index,read,_,_,numeric⟩ := page.read
  obtain ⟨row,rd,link⟩ := tip.field
  obtain ⟨data,_,td,_⟩ := tip.descriptor
  rw [NavigationPageArena.flat] at read
  obtain ⟨input,rdIn,shape⟩ := LeafPage.Numeric.physical (localKept _ _ _ _ read)
  have fl : input 0=.ptr lo := congrFun shape 0
  have fr : input 1=.ptr hi := congrFun shape 1
  have ft : input 2=.ptr index := congrFun shape 2
  let patched := Function.update (Function.update data 0 (.ptr lo)) 1 (.ptr hi)
  let written := Function.update row 0 (Word.ptr index)
  let heap := (s.heap.insert d patched).insert r written
  let v := (((s.put 4 (.ptr lo)).put 5 (.ptr hi)).put 6 (.ptr index)).put 7 (.ptr d)
  let u : NavigationCommit.Mem := ⟨v.reg,heap⟩
  have ev : repoint.exec s=some u := by
    simp [repoint,ops,Script.exec,Atom.exec,Store.put,Function.update,ptr,rdIn,fl,fr,ft,dest,rd,link,td,
      Finmap.lookup_insert_of_ne _ tip.distinct.symm,written,patched,heap,v,u]
  have eq := PairPage.identical run (repoint.sound 0 ev).1
  obtain ⟨q,hit,value⟩ := stored
  have pub : u.heap.lookup r=some written := Finmap.lookup_insert _
  rw [eq] at hit
  obtain rfl := Option.some.inj (hit.symm.trans (LeafPage.data pub))
  have id_ : index=root := Word.ptr.inj value
  rw [←id_];exact numeric

theorem commit (child childSlot : α→ℕ) (s : NavigationCommit.Mem) (st : Sentinels.Symbolic.RecordKeys.Store α)
    (old : List ℕ) {fb tag image history new}
    (base : SecondaryHeader.At s.heap r a image history) (owned : Owned s.heap a old)
    (private_ : Foreign old r a image) (dest : s.reg 45=.ptr r) (ptr : s.reg 0=.ptr new)
    (arity : s.reg 40=.scalar (st.arity:ℝ)) (tip : ParentTip s.heap r d a old image)
    (page : Ref child (core s.heap r d a (More A old)) st.dir new)
    (canon : NavigationTraversal.Canonical st.dir)
    (bounds : ∀e∈items st.dir,NavigationBuildMachine.Bounds child childSlot fb tag (core s.heap r d a (More A old)) e)
    (liveA : A⊆s.heap.keys) :
    ∃u time peak,NavigationCommit.program.Runs s u time peak ∧ Visible child childSlot fb tag u.heap r a st A ∧
      NavigationCommit.tail u.heap d=NavigationCommit.tail s.heap d := by
  have grow := relax s.heap r d a old A
  obtain ⟨t,root,edit,_,keys,addr,count,source,sec,secured,_,frame,_⟩ :=
    NavigationCommit.repoint_runs child childSlot id s r st old base owned private_ dest ptr tip
      (page.mono grow) canon (fun e mem => (bounds _ mem).mono grow)
  have extra := after (r:=r) frame a (More A old)
  have numeric := fields (st:=st) dest ptr tip edit source.entry page
  unfold Ordinary at numeric
  obtain ⟨u,_,_,run,v⟩ := renew child childSlot t st old sec secured private_ (addr.trans dest)
    (count.trans arity) source (numeric.mono extra) (fun e mem => (bounds _ mem).mono extra) (keys ▸ liveA)
  have complete := Routine.seq_runs 0 edit run
  obtain ⟨u',_,_,_,_,_,full,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,tail⟩ :=
    NavigationCommit.commit_runs child childSlot id id s r st old base owned private_ dest ptr arity tip
      (page.mono grow) canon (fun e mem => (bounds _ mem).mono grow)
  have eq := PairPage.identical (P:=NavigationCommit.program) complete full
  exact ⟨u,_,_,complete,v,eq.symm ▸ tail⟩
end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Shield
