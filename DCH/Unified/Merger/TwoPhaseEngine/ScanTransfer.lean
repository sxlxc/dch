module
public import DCH.Unified.Merger.TwoPhaseEngine.ScanFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Refine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands MergerCharges CertRefine ColumnRay SymbolicApply PerturbCmp Overlay
open TieBookWrapper (Heap)
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params} {sd : Bool}
  {s t y : State} {j : Job S T H} {x : Data} {g h base : Heap} {w : Word} {n i : ℕ}
  {loc : Point → Loc} {start : Point} {c : PointCertificate S T H} {l r : ColumnRay.Shot}
  {js : List (Job S T H)} {done : List SiteData}

open Contact OracleArray
variable {a b : ColumnRay.Shot} {sl : Slice (SiteInput S)} {back : Bool} {k : ℕ}

theorem PairFrame.swap (p : PairFrame h l r) : PairFrame h r l :=
  ⟨p.second,p.first,p.apart.separate.symm,p.apart.east,p.apart.west,p.apart.ne.symm⟩

structure Walked (s t : State) (l a : ColumnRay.Shot) (τ : Params) (sl : Slice (SiteInput S))
    (k : ℕ) : Prop where
  trimmed : ∃ f, TieBookWrapper.Split s.heap l.site.storage f ∧ Trimmed s t l a f τ sl
  cost : k + 24 + coreOracleCost * (l.site.inner.length - a.site.inner.length) +
    siteReserve a.site ≤ siteReserve l.site

theorem Walked.pair (walk : Walked s t l a τ sl k) (pre : PairFrame s.heap l r) :
    PairFrame t.heap a r := by
  obtain ⟨f,part,post⟩ := walk.trimmed
  have new := post.frame
  have addr : a.site.addr = l.site.addr := by
    obtain ⟨_,_,_,_,_,_,_,rfl⟩ := post.update
    rfl
  have rest (p) (m : p ∉ l.site.storage) (ne : p ≠ l.site.addr) (live : p ∈ s.heap) :
      p ∉ a.site.storage ∧ t.heap.lookup p = s.heap.lookup p := by
    rw [part.eq,Finmap.mem_union] at live
    have off : p ∉ a.site.storage := fun bad => new.sep _ bad
      (Finmap.mem_insert.mpr (.inr (live.resolve_left m)))
    exact ⟨off,by rw [new.eq,Finmap.lookup_union_right off,
      Finmap.lookup_insert_of_ne _ (addr.symm ▸ ne),part.eq,Finmap.lookup_union_right m]⟩
  obtain ⟨⟨op,sub,tr⟩,head,bare⟩ := pre.second
  have hd := rest _ pre.apart.east pre.apart.ne.symm (Finmap.mem_of_lookup_eq_some head)
  have tree (p) (m : p ∈ r.site.storage) :
      p ∉ a.site.storage ∧ t.heap.lookup p = s.heap.lookup p := by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp m
    exact rest _ (fun bad => pre.apart.separate _ bad m) (fun e => pre.apart.west (e ▸ m))
      (Finmap.mem_of_lookup_eq_some (sub _ _ rd))
  exact ⟨⟨post.opened,(swapSplit new).read (Finmap.lookup_insert _),
      fun m => new.sep _ m (Finmap.mem_insert.mpr (.inl rfl))⟩,
    ⟨⟨op,fun _ _ rd => (tree _ (Finmap.mem_of_lookup_eq_some rd)).2.trans (sub _ _ rd),tr⟩,
      hd.2.trans head,bare⟩,⟨fun _ m bad => (tree _ bad).1 m,
      addr.symm ▸ pre.apart.west,hd.1,addr.symm ▸ pre.apart.ne⟩⟩

theorem PairFrame.walk (pre : PairFrame s.heap l r) (align : Aligned l.site back y τ sl)
    (target : saved s (arg 7) = bankRegs y 6) (cur : s.reg (port 0) = .ptr l.site.addr) :
    ∃ t k a, (trimRoutine back).Runs s t k s.size ∧ Walked s t l a τ sl k ∧ PairFrame t.heap a r := by
  obtain ⟨f,part,_⟩ := DisjointCoreFront.separate pre.first.tree.2.1
  obtain ⟨t,k,a,go,_,out,cost⟩ := trim_runs align target cur pre.first.header
    pre.first.tree part pre.first.bare
  have walk : Walked s t l a τ sl k := ⟨⟨f,part,out⟩,cost⟩
  exact ⟨_,_,_,go,walk,walk.pair pre⟩

end DCH.Unified.Merger.TwoPhaseEngine.Refine
