module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactTrimSides
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open OracleArray CertRefine Set
open SplitterFast (fastSplitter)
variable {z : SiteData} {v : Loc} {pre post : List Loc} {back : Bool}

open TieBookWrapper (Split)
open Refine
variable {S : Finset Point} {sl : Slice (SiteInput S)} {j : ColumnRay.Shot}

def unhook : Step R_tp 10 := .seqList [
  .copy (port 0) (slot anchor),.read (port 0) 9 (slot (arg 8)),.clear (slot (arg 9)),
  .write (port 0) 9 (slot (arg 9))]

def unhooked (s : State) (j : ColumnRay.Shot) : State :=
  ⟨(Phase.ready s j.work).reg,s.heap.insert j.site.addr (siteRow j.site j.p j.q j.l j.r)⟩

theorem unhook_runs (cur : s.reg (port 0) = .ptr j.site.addr)
    (head : s.heap.lookup j.site.addr = some (j.header j.l j.r)) :
    (unhook.toRoutine (port 27)).Runs s (unhooked s j) 7 s.size := by
  have row : Function.update (j.header j.l j.r) 9 .nil = siteRow j.site j.p j.q j.l j.r := by
    funext i;fin_cases i <;> rfl
  have sep (i k) : port i ≠ slot k := (apart k i).symm
  refine (Step.sound unhook _ ?_).1
  simp [unhook,Step.seqList,Step.exec,unhooked,Phase.ready,Store.put,sep,cur,head,row]
  rfl

def trimRoutine (back : Bool) : Machine :=
  .seq (port 27) (unhook.toRoutine (port 27)) (walkSiteRoutine back)

structure Trimmed (s t : State) (j y : ColumnRay.Shot) (f : Heap) (τ : Params)
    (sl : Slice (SiteInput S)) : Prop where
  retained : y.site.inner.map (Loc.eval τ) = sl.items.map SiteInput.p
  length : y.site.keys.length = y.site.inner.length
  sublist : y.site.inner.Sublist j.site.inner
  canonical : j.site.keys = Candidate.keys j.site.inner → y.site.keys = Candidate.keys y.site.inner
  opened : OpenHandle t.heap y
  update : ∃ vs ks a m g b d, y = {j with site := Walk.trim j.site vs ks a m g, p := b, q := d}
  frame : Split t.heap y.site.storage (f.insert y.site.addr (y.header y.l y.r))
  current : t.reg (port 0) = .ptr y.site.addr
  bank : saved t = saved (Phase.ready s j.work)

theorem trim_runs (align : Aligned j.site back u τ sl)
    (target : saved s (arg 7) = bankRegs u 6)
    (cur : s.reg (port 0) = .ptr j.site.addr)
    (head : s.heap.lookup j.site.addr = some (j.header j.l j.r))
    (op : OpenHandle s.heap j) (part : Split s.heap j.site.storage f)
    (bare : j.site.addr ∉ j.site.storage) :
    ∃ t k y, (trimRoutine back).Runs s t k s.size ∧
      Hardware.Audited (trimRoutine back) s t k s.size ∧ Trimmed s t j y f τ sl ∧
      k + 24 + coreOracleCost * (j.site.inner.length - y.site.inner.length) +
        siteReserve y.site ≤ siteReserve j.site := by
  obtain ⟨vs,⟨len,ks,pre,xs,k,cut,first,nz,rest,size,sublist,canonical⟩,eq⟩ := align
  obtain ⟨isOpen,_,n,rep,phi⟩ := op
  have hp := swapSplit ((swapSplit part).insert bare (siteRow j.site j.p j.q j.l j.r))
  obtain ⟨_,cursor,work,_,pos⟩ := Phase.prepare_runs cur head
  have one := unhook_runs (j:=j) cur head
  have tgt : saved (unhooked s j) (arg 7) = bankRegs u 6 := by
    rw [←target]
    simp (disch := apply Fusion.slots_ne;decide) only [unhooked,Fusion.reg_saved,
      Phase.ready,Store.put,Function.update_of_ne]
  obtain ⟨t,c,a,b,m,g,d,two,bank,ptr,sp,tree,sz,fee⟩ :=
    walkSiteRoutine_runs (s:=unhooked s j) (x:=(k,bankRegs u 6)) pos (Finmap.lookup_insert _)
      cursor tgt nz first rep hp phi cut len rest size
  let z := Walk.trim j.site vs ks a (fastSplitter.openPhi (traversal back xs) m) g
  let y := {j with site := z, p := b, q := d}
  have run : (trimRoutine back).Runs s t (7+1+c) s.size :=
    (Routine.seq_runs _ one two).mono le_rfl (max_le le_rfl one.output_size)
  change saved (Phase.ready s j.work) (arg 8) = j.work at work
  change Split t.heap g ((f.insert j.site.addr _).insert j.site.addr
    (siteRow z b d j.l j.r (saved (Phase.ready s j.work) (arg 8)))) at sp
  rw [work,Finmap.insert_insert] at sp
  refine ⟨_,_,y,run,Hardware.audited run,⟨eq,size,sublist,canonical,⟨isOpen,fun _ _ rd => sp.read rd,
    m,tree,?_⟩,⟨_,_,_,_,_,_,_,rfl⟩,sp,ptr,bank⟩,?_⟩
  · change fastSplitter.openPhi _ _ = fastSplitter.openPhi (keys ks vs) m
    rw [rest]
  change z.inner.length + _ = _ at sz
  rw [show j.site.inner.length - y.site.inner.length = pre.length + 1 by
    change j.site.inner.length - z.inner.length = _;omega]
  change _ + siteReserve z ≤ _ at fee
  change _ + siteReserve z ≤ _
  omega

end DCH.Unified.Merger.TwoPhaseEngine.Contact
