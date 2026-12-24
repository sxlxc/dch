module

public import DCH.Hull.ChartBucketFitFirstVisible
import Mathlib.Tactic

/-! Numeric endpoint pointers are propagated to a parent when a child
page splits. Both addresses avoid every protected secondary or caller row. -/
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


def Numeric (h : Rows 6) (d : ℕ) (A : Finset ℕ) :=
  ∃data lo hi,h.lookup d=some data ∧ data 0=.ptr lo ∧ data 1=.ptr hi ∧ lo∉A ∧ hi∉A

theorem Numeric.move (data : Numeric h d A)
    (keep : BucketMemory.Native.Historical.Preserves h k) : Numeric k d A := by
  obtain ⟨row,l,u,rd,rest⟩ := data
  exact ⟨row,l,u,keep _ _ rd,rest⟩

theorem numeric_fields {s t : NavigationCommit.Mem} {new image}
    (dest : s.reg 45=.ptr r) (ptr : s.reg 0=.ptr new)
    (tip : ParentTip s.heap r d a old image)
    (run : (repoint.code 0).Runs s t 14 s.size)
    (page : Ref child (core s.heap r d a (More A old)) st.dir new) :
    Numeric t.heap d A := by
  obtain ⟨lo,hi,index,read,low,high,_⟩ := page.read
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
  rw [eq]
  have outside {i x} (rd : (core s.heap r d a (More A old)).lookup i=some x) : i∉A := by
    rw [NavigationPageArena.flat] at rd
    have mask_ := disjoint A (r::d::a::old) _ _ rd
    rw [mask_lookup] at mask_
    intro mem
    rw [ite_eq_left mem] at mask_
    contradiction
  have saved : u.heap.lookup d=some patched :=
    (Finmap.lookup_insert_of_ne _ tip.distinct).trans (Finmap.lookup_insert _)
  exact ⟨_,_,_,saved,rfl,rfl,outside low,outside high⟩

theorem numeric_commit (child childSlot : α→ℕ) (s : NavigationCommit.Mem) (st : Sentinels.Symbolic.RecordKeys.Store α)
    (old : List ℕ) {fb tag image history new}
    (base : SecondaryHeader.At s.heap r a image history) (owned : Owned s.heap a old)
    (private_ : Foreign old r a image) (dest : s.reg 45=.ptr r) (ptr : s.reg 0=.ptr new)
    (arity : s.reg 40=.scalar (st.arity:ℝ)) (tip : ParentTip s.heap r d a old image)
    (page : Ref child (core s.heap r d a (More A old)) st.dir new)
    (canon : NavigationTraversal.Canonical st.dir)
    (bounds : ∀e∈items st.dir,NavigationBuildMachine.Bounds child childSlot fb tag (core s.heap r d a (More A old)) e)
    :
    ∃u time peak,NavigationCommit.program.Runs s u time peak ∧ Numeric u.heap d A := by
  have grow := relax s.heap r d a old A
  obtain ⟨t,root,edit,_,keys,addr,count,source,sec,secured,_,frame,_⟩ :=
    NavigationCommit.repoint_runs child childSlot id s r st old base owned private_ dest ptr tip
      (page.mono grow) canon (fun e mem => (bounds _ mem).mono grow)
  obtain ⟨u,_,_,_,_,run,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,stay,_⟩ :=
    NavigationRenewal.renew_runs child childSlot id id t r st old sec secured private_
      (addr.trans dest) (count.trans arity) source
  obtain ⟨data,l,p,rd,rest⟩ := numeric_fields (st:=st) dest ptr tip edit page
  exact ⟨_,_,_,Routine.seq_runs 0 edit run,_,l,p,
    (stay d tip.external.1 tip.external.2.1 (Finmap.mem_of_lookup_eq_some rd)).trans rd,rest⟩

open PagePackMachine (Forest)


theorem numeric_repack (child childSlot : α→ℕ) (s : NavigationRepack.Mem) (fallback : Item α) (xs : List (Item α))
    (arity : ℕ) (ordinary history : List ℕ) {v n i w}
    (resident : Resident s.heap r d a v n ordinary history)
    (head : s.reg 17=w) (whenEmpty : xs=[] → s.reg 14=.ptr i)
    (dest : s.reg 45=.ptr r) (count : s.reg 40=.scalar (arity:ℝ))
    (saved : Ref child (core (Arena.clearedRows s.heap ordinary) r d a (More A history)) (.tip fallback) i)
    (stream : Forest child (core (Arena.clearedRows s.heap ordinary) r d a (More A history)) w (xs.map Page.tip))
    (bounds : ∀e∈(if xs=[] then [fallback] else xs),NavigationBuildMachine.Bounds child childSlot fb tag
      (core (Arena.clearedRows s.heap ordinary) r d a (More A history)) e)
    (safe : A⊆(Arena.clearedRows s.heap ordinary).keys) :
    ∃u time peak,NavigationRepack.program.Runs s u time peak ∧ Numeric u.heap d A := by
  let base_ := Arena.clearedRows s.heap ordinary
  let st := (Sentinels.Symbolic.RecordKeys.Store.pack fallback xs arity).ret
  obtain ⟨page,pageRead,descPort⟩ := resident.tip.field
  obtain ⟨descriptor,term,dRead,branch,empty,termRead⟩ := resident.tip.descriptor
  obtain ⟨_,hRead,_⟩ := resident.base.header
  have dLive : d∈base_.keys := Finmap.mem_of_lookup_eq_some dRead
  have rLive : r∈base_.keys := Finmap.mem_of_lookup_eq_some pageRead
  have aLive : a∈base_.keys := Finmap.mem_of_lookup_eq_some hRead
  have navLive {j} (hit : j∈history) : j∈base_.keys := resident.nav.managed.live (List.mem_toFinset.mpr hit)
  have live : (r::d::a::More A history).toFinset⊆base_.keys := by
    intro j hit
    simp only [List.mem_toFinset,List.mem_cons,More,List.mem_append,Finset.mem_toList] at hit
    rcases hit with rfl|rfl|rfl|mem|mem
    · exact rLive
    · exact dLive
    · exact aLive
    · exact navLive mem
    · exact safe mem
  obtain ⟨t,ord,_,pack,newPtr,dest',count',numeric,_,_,_,_,frame,desc,restore⟩ :=
    NavigationPageArena.renew_runs child s fallback xs arity r d a (More A history) ordinary
      resident.receipt (alive dLive).2 ⟨page,localKept _ _ _ _ pageRead,descPort⟩ dest live saved stream head whenEmpty
  have whole : Kept (Arena.project base_) (Arena.project t.heap) := by
    intro j row rd;unfold base_ at rd;rw [←restore] at rd;exact localKept _ _ _ _ rd
  have grow (blocked : List ℕ) : Kept (core base_ r d a blocked) (core t.heap r d a blocked) := by
    rw [NavigationPageArena.flat,NavigationPageArena.flat];exact hide whole _
  have stay (j) (ne : j≠d) (mem : j∈base_.keys) : t.heap.lookup j=base_.lookup j := by
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp mem
    exact (frame j row ne hit).trans hit.symm
  have base := NavigationRetirement.base_move resident.base (stay _ resident.tip.distinct.symm rLive)
    (stay _ resident.tip.external.1.symm aLive)
    (fun j mem => stay j (fun eq => resident.tip.external.2.2 (eq ▸ mem)) (resident.base.state.live mem))
  have old := resident.nav.move (stay _ resident.tip.external.1.symm aLive)
    (fun j mem => stay _ (fun eq => resident.tip.external.2.1 (eq ▸ mem)) (navLive mem))
  obtain ⟨_,rd,fields,_⟩ := desc descriptor dRead
  have ttip : ParentTip t.heap r d a history v :=
    ⟨⟨_,(stay _ resident.tip.distinct.symm rLive).trans pageRead,descPort⟩,
      ⟨_,term,rd,(congrFun fields 2).trans branch,(congrFun fields 3).trans empty,grow _ _ _ termRead⟩,
      resident.tip.distinct,resident.tip.external⟩

  have entries (e) (mem : e∈items st.dir) :=
    (bounds e (by rwa [NavigationCanonical.pack_items] at mem)).mono (grow _)
  obtain ⟨u,_,_,run,data⟩ := numeric_commit child childSlot t st history base old resident.external dest' newPtr
    (count'.trans count) ttip numeric (NavigationCanonical.pack ..) entries
  exact ⟨_,_,_,Routine.seq_runs 0 pack run,data⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Shield
