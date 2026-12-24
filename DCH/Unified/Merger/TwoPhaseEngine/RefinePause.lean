module
public import DCH.Unified.Merger.TwoPhaseEngine.PauseClean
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

/-- The pause leaf of ordinary-cell refinement. Both bounds are
reinstalled with clear work fields, and the old tail becomes current. -/
theorem pause_runs (pause : PayloadPause query)
    (bits : ExactColors (z:=z) u.rows.items a.redExit d.blueExit c)
    {lane : List Loc} (frame : Access.Frame s' lane z prev next lowWord highWord w g)
    (pos : (low s').reg 0 = .ptr z.addr)
    (shrink : z.closed = true → ∃ old, fastSplitter.closed z.handle z.entries old
      z.splitterPhi z.storage ∧ old.Shrinks c)
    (oracle : SplitterIO.Oracle shadowOracle coreOracleCost g (Shadow.lineWord (facingLine z.lo))
      (Shadow.lineWord (facingLine z.hi)) z.entries c)
    (nd : z.ids.Nodup)
    (lines : ∀ l, l ∈ z.lo.line ∨ l ∈ z.hi.line → g.lookup l.addr = some (lineRow l))
    (lo : z.lo.matches τ false a) (hi : z.hi.matches τ true d)
    (points : z.inner.map (Loc.eval τ) = u.rows.items.map SiteInput.p)
    (orient : Oriented x b [z]) :
    let cap := s'.size+6+fastSplitter.C*(1+z.entries.length)
    ∃ t k root q h, let y := suspend z root q h
      (probeBranch z.closed).Runs s' t k cap ∧ Hardware.Audited (probeBranch z.closed) s' t k cap ∧
      saved t = pushed s' z [y] ∧ (low t).reg 0 = w ∧ Clean t.heap y ∧
      Split t.heap h (Archive.clean g y (saved s' (arg 2)) (saved s' (arg 3))) ∧
      fastSplitter.closed y.handle y.entries c y.splitterPhi y.storage ∧
      y.lo.matches τ false a ∧ y.hi.matches τ true d ∧ Oriented x b [y] ∧
      y.inner.map (Loc.eval τ) = pause.saved.rows.items.map SiteInput.p ∧ y.polarity = z.polarity ∧
      k + siteReserve y ≤ siteReserve z + probeFee + 49 := by
  intro cap
  obtain ⟨t,v,k,sites,run,bank,heap,answer,tail,_⟩ :=
    Access.probeBranch_runs pos (pause_input pause bits frame shrink oracle)
  rcases answer with ⟨_,root,q,h,rfl,closed,part,_read,_cur,pay⟩|
    ⟨_,i,_,_,_,_,_,_,_,_,free,_⟩
  · rw [←heap] at part
    have tail' : (low t).reg 0 = w := by
      rcases tail with good|⟨_,_,bad,_⟩
      · exact good.2
      simp at bad
    refine ⟨t,_,root,q,h,run,Hardware.audited run,bank,tail',
      pause_clean frame.detached nd lines closed part,part,closed,lo,hi,?_,points,rfl,?_⟩
    · intro z' mem
      rw [List.mem_singleton.mp mem]
      exact orient z List.mem_cons_self
    omega
  exact (pause.covered i ((free_iff query bits i).mp free)).elim


end Refine

end DCH.Unified.Merger.TwoPhaseEngine
