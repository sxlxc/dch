module
public import DCH.Unified.Merger.TwoPhaseEngine.SplitGeometry
public import DCH.Unified.Merger.TwoPhaseEngine.StampTransfer
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


namespace Refine
open CertRefine Archive
open SplitterFast (fastSplitter)

variable {S T : Finset Point} {H : Finset Shortcut} {a d : SiteEnd S T H}
  {z : SiteData} {c : ProtectedColoring z.entries.length} {u : PayloadState S}
  {query : PayloadQuery u a d} {s' t : State} {g h : Heap} {x : Data}
  {l lowWord highWord w prev next : Word} {n : ℕ}

def Shrinking (z : SiteData) (c : ProtectedColoring z.entries.length) :=
  z.closed = true → ∃ old, fastSplitter.closed z.handle z.entries old
    z.splitterPhi z.storage ∧ old.Shrinks c

theorem fresh_shrinks
    (tree : fastSplitter.closed z.handle z.entries (SplitterIO.allBoth _) z.splitterPhi z.storage)
    (c : ProtectedColoring z.entries.length) : Shrinking z c :=
  fun _ => ⟨_,tree,OracleArray.Slice.all_shrinks c⟩

variable {lane : List Loc} {ls rs : List TaggedPoint}

theorem probe_input (frame : Access.Frame s' lane z prev next lowWord highWord w g)
    (shrink : Shrinking z c)
    (oracle : SplitterIO.Oracle shadowOracle coreOracleCost g (Shadow.lineWord (facingLine z.lo))
      (Shadow.lineWord (facingLine z.hi)) z.entries c)
    (plain : z.owner = none) (cur : Direct.Cursors (g.erase z.addr) lowWord highWord ls rs)
    (inner : ∀ v ∈ z.inner, ∃ i j, ShadowNeighbors lane v (some i) (some j)) :
    Access.ProbeInput s' z prev next lowWord highWord w c g (ls.length + rs.length) lane := by
  refine ⟨frame.cur,frame.closed,frame.zero,frame.tail,?_,frame.split,frame.detached,
    frame.head,oracle,Access.divide cur plain frame.opened frame.reads ?_⟩
  · have tree := frame.tree
    split at tree
    next h => rw [ite_eq_left h];exact shrink h
    next h => rwa [ite_eq_right h]
  intro i e _ key
  have m := List.mem_of_mem_drop (List.mem_of_mem_head? key)
  obtain ⟨v,mv,hv⟩ := List.mem_map.mp (List.of_mem_zip m).2
  obtain ⟨a,b,adj⟩ := inner v mv
  exact ⟨v,b,a,hv.symm,adj⟩

/-- A single branch dispatch, with one budget for either outcome. -/
theorem step_runs (frame : Access.Frame s' lane z prev next lowWord highWord w g)
    (pos : (low s').reg 0 = .ptr z.addr) (query : PayloadQuery u a d)
    (bits : ExactColors (z:=z) u.rows.items a.redExit d.blueExit c)
    (shrink : Shrinking z c)
    (oracle : SplitterIO.Oracle shadowOracle coreOracleCost g (Shadow.lineWord (facingLine z.lo))
      (Shadow.lineWord (facingLine z.hi)) z.entries c)
    (plain : z.owner = none) (cur : Direct.Cursors (g.erase z.addr) lowWord highWord ls rs)
    (inner : ∀ v ∈ z.inner, ∃ i j, ShadowNeighbors lane v (some i) (some j))
    (nd : z.ids.Nodup)
    (lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → g.lookup l.addr = some (lineRow l))
    (lo : z.lo.matches τ false a) (hi : z.hi.matches τ true d)
    (points : z.inner.map (Loc.eval τ) = u.rows.items.map SiteInput.p)
    (orient : Oriented x b [z]) :
    let cap := s'.size+6+fastSplitter.C*(1+z.entries.length)
    ∃ t k sites, (probeBranch z.closed).Runs s' t k cap ∧
      Hardware.Audited (probeBranch z.closed) s' t k cap ∧
      k + archiveReserve sites ≤ siteReserve z + probeFee + 129 ∧
      ((∃ (pause : PayloadPause query) (y : SiteData), sites = [y] ∧
        saved t = pushed s' z [y] ∧ (low t).reg 0 = w ∧ Clean t.heap y ∧
        y.lo.matches τ false a ∧ y.hi.matches τ true d ∧ Oriented x b [y] ∧
        y.inner.map (Loc.eval τ) = pause.saved.rows.items.map SiteInput.p ∧
        y.polarity = z.polarity ∧ y.owner = none ∧ (∀ V K, Stamp.Guards τ S V K y) ∧
        ∃ root q h, y = suspend z root q h ∧
          Split t.heap h (Archive.clean g y (saved s' (arg 2)) (saved s' (arg 3)))) ∨
      (∃ i, ∃ l r : ColumnRay.Shot, sites = [l.site,r.site] ∧ saved t = saved s' ∧ query.colors.Uncolored (i+1) ∧
        Branch z s' t g (i+1) l r ∧
        sliceLen t.heap (true,l.site) + sliceLen t.heap (false,r.site) = ls.length+rs.length ∧ Access.Origins lane [l.site,r.site])) := by
  intro cap
  rcases query.dichotomy with ⟨⟨stop⟩⟩|⟨⟨pivot⟩⟩
  · obtain ⟨t,k,root,q,h,run,audit,bank,tail,clean,part,tree,ml,mr,dir,pts,side,bill⟩ :=
      pause_runs stop bits frame pos shrink oracle nd lines lo hi points orient
    refine ⟨t,k,_,run,audit,?_,.inl ⟨stop,_,rfl,bank,tail,clean,ml,mr,dir,pts,side,plain,
      fun _ _ => Stamp.Guards.paused tree lo hi points.symm bits,root,q,h,rfl,part⟩⟩
    simp only [archiveReserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
  obtain ⟨t,k,i,l,r,run,audit,bank,free,out,len,bill,ori⟩ :=
    split_runs pivot bits (probe_input frame shrink oracle plain cur inner) pos
  cases i with
  | zero => have := free.real;omega
  | succ i => exact ⟨t,k,_,run,audit,bill,.inr ⟨i,l,r,rfl,bank,free,out,len,ori⟩⟩


end Refine

end DCH.Unified.Merger.TwoPhaseEngine
