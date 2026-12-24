module
public import DCH.Unified.Merger.PhysMergerFinal.Trim.Entries
import Mathlib.Tactic

/-! End deletions pay for their machine steps, retain credit for the
contact search, and restore the worklist link. The two fingers returned
in the header represent the remaining splitter, even when it is empty. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Trim
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open ColumnRay TwoPhaseEngine
open SplitterFast (fastSplitter)
open FingerTree24SplitJoin (Rep)
open scoped Classical

structure Result (s t : State) (z y : SiteData) (back : Bool) (pre post : List Loc)
    (f : Heap) (l r w : Word) : Prop where
  keptBank : Keep s t
  current : t.reg (port 0) = .ptr z.addr
  shape : y = Walk.trim z (kept back pre post) (keys z back pre.length)
    y.handle y.splitterPhi y.storage
  length : y.keys.length = y.inner.length
  sublist : y.inner.Sublist z.inner
  canonical : z.keys = Candidate.keys z.inner → y.keys = Candidate.keys y.inner
  opened : y.closed = false
  tree : ∃ p q n, Rep y.handle p q y.entries n y.storage ∧
    y.splitterPhi = fastSplitter.openPhi y.entries n ∧
    Split t.heap y.storage (f.insert z.addr (siteRow y p q l r w))

variable {s t : State} {z y : SiteData} {p q l r w : Word} {v : Loc}
  {pre post : List Loc} {back : Bool} {f : Heap}

theorem program_runs (back : Bool) (cur : bankRegs s 0 = .ptr z.addr)
    (target : bankRegs s 6 = .ptr v.cache)
    (part : Split s.heap z.storage f) (rd : f.lookup z.addr = some (siteRow z p q l r w))
    (open_ : z.closed = false) (rep : Opening.Represents z p q)
    (eq : z.inner = pre ++ v::post) (len : z.keys.length = z.inner.length)
    (nd : (z.inner.map Loc.cache).Nodup) :
    ∃ t k y, (program back).Runs s t k s.size ∧ Hardware.Audited (program back) s t k s.size ∧
      Result s t z y back pre post f l r w ∧
      k + 14 + coreOracleCost * (z.inner.length - y.inner.length) + siteReserve y ≤ siteReserve z := by
  rw [Opening.Represents,ite_eq_right (by simp [open_])] at rep
  obtain ⟨n,tree,phi⟩ := rep
  obtain ⟨length,sub,canon,removed,rest,key,cut,first,items⟩ := splitAt back eq len nd
  have old := swapSplit part
  have bare : z.addr ∉ z.storage := old.sep _ (Finmap.mem_of_lookup_eq_some rd)
  obtain ⟨firstRun,pos,anchor_,hit,next⟩ := prepare_runs cur (old.read rd)
  let u := staged s z p q l r w
  have sp : Split u.heap z.storage (f.insert z.addr (siteRow z p q l r)) :=
    swapSplit (old.insert bare _)
  obtain ⟨a,c,handle,left,m,g,right,go,bank,atHead,split,tree',size,fee⟩ :=
    walkSiteRoutine_runs (s:=u) (x:=(key,.ptr v.cache)) pos (Finmap.lookup_insert _)
      anchor_ (hit.trans target) (by simp) first tree sp phi cut len items length
  let y := Walk.trim z (kept back pre post) (keys z back pre.length) handle
    (fastSplitter.openPhi (traversal back rest) m) g
  obtain ⟨t,last,heap,ptr,safe⟩ := restore_runs bank atHead
  have full : (program back).Runs s t (13+1+(c+1+3)) s.size :=
    (Routine.seq_runs _ firstRun (Routine.seq_runs _ go last)).mono le_rfl
      (max_le le_rfl (max_le firstRun.output_size (go.output_size.trans firstRun.output_size)))
  refine ⟨t,_,y,full,Hardware.audited full,
    ⟨safe,ptr,rfl,length,sub,canon,open_,left,right,m,tree',?_,?_⟩,?_⟩
  · exact congrArg (fun es => fastSplitter.openPhi es m) items.symm
  · rw [heap]
    change Split a.heap g ((f.insert z.addr _).insert z.addr
      (siteRow y left right l r (saved (staged s z p q l r w) (arg 8)))) at split
    rw [next,Finmap.insert_insert] at split
    exact split
  change y.inner.length + (removed.length+1) = _ at size
  rw [show z.inner.length - y.inner.length = removed.length+1 by omega]
  change c + 32 + _ + siteReserve y ≤ _ at fee
  omega

end DCH.Unified.Merger.PhysMergerFinal.Start.Trim
