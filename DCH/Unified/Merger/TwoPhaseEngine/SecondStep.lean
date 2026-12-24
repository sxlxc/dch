module
public import DCH.Unified.Merger.TwoPhaseEngine.SecondRead
public import DCH.Unified.Merger.TwoPhaseEngine.Coalesce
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


open Set TaggedLane ColumnRay Fusion
namespace Second
variable {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable T}
    {block : HeldSegment S H tab} {τ : Params} {z : SiteData} {side : Bool}
    {x : Data} {f : Heap} {lane : List Loc}

open FingerTree24Mut
variable {s : State} {j : PointerBridgeSearch.Links} {I : Inputs} {K : Finset Point}
  {b : Bool} {zs : List SiteData}

open MergerBands DCH.Unified.JoinDelete
variable {u : Opening.Mem} {regs : Fin R_tp → Word}

def bandLifetime := Routine.seq (port 27) openBand releasePaddedRoutine
def bandRate := TaggedBuild.rate + C_col_free
def bandPeak (h : Heap) (n : ℕ) := h.keys.card + C_col_space*(1+n)

theorem bandLifetimeNodes_runs (work : Worklist s.heap (z::zs)) (cur : (low s).reg 1 = .ptr z.addr)
    (live : NodeRows x s.heap b) (path : Tagged s.heap (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T) (model : CandidateModels side τ block z)
    (lo : z.lo.vertex ∈ x.lane b) (hi : z.hi.vertex ∈ x.lane b)
    (legal : I.Legal) (src : (x.lane b).map Loc.point = source I K b) :
    ∃ y, bandLifetime.Runs s y (15+bandRate*(1+z.inner.length)) (bandPeak s.heap z.inner.length) ∧
      y.heap = s.heap := by
  obtain ⟨_,_,_,t,o,q,k,_,len,_,go,sp,tree,bill⟩ :=
    openBandNodes_runs work cur live path chain model lo hi legal src
  obtain ⟨y,free,hp⟩ := releasePaddedRoutine_runs tree sp.eq sp.sep
  rw [len] at free
  rw [candidate_length model]
  exact ⟨_,(Routine.seq_runs (port 27) go free).mono (by rw [bandRate,Nat.add_mul];omega)
    (max_le le_rfl go.output_size),hp⟩

def tick : WideCode := .seq (Fin.castAdd R_tp (win 8))
  (Banks.feed (.skip R_win 10) bandLifetime (win 1) (port 1))
  ((rRead (win 1) 9 (win 1)).bank R_tp)

theorem tickNodes_runs (regs : Fin R_tp → Word) (work : Worklist u.heap (z::zs))
    (cur : u.reg (win 1) = .ptr z.addr)
    (live : NodeRows x u.heap b) (path : Tagged u.heap (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T) (model : CandidateModels side τ block z)
    (lo : z.lo.vertex ∈ x.lane b) (hi : z.hi.vertex ∈ x.lane b)
    (legal : I.Legal) (src : (x.lane b).map Loc.point = source I K b) :
    let next := front (zs.map SiteData.addr)
    ∃ regs', tick.Runs (Banks.store u.reg regs u.heap)
      (Banks.store (u.put (win 1) next).reg regs' u.heap)
      (20+bandRate*(1+z.inner.length)) (bandPeak u.heap z.inner.length) := by
  intro next
  let a : State := (Store.mk regs u.heap).put (port 1) (u.reg (win 1))
  have ptr : (low a).reg 1 = .ptr z.addr := by rw [Fusion.reg_low];simp [a,Store.put,cur]
  obtain ⟨y,go,hp⟩ := bandLifetimeNodes_runs (s:=a) work ptr live path chain model lo hi legal src
  have pass := Banks.feed_runs (win 1) (port 1) (Routine.skip_runs u) go
  rw [hp] at pass
  obtain ⟨⟨_,_,_,_,_,_,lk,_⟩,_⟩ := work
  have move : (rRead (win 1) 9 (win 1)).Runs u (u.put (win 1) next) 1 u.size :=
    rRead_runs u _ _ _ cur lk
  have pair := Routine.seq_runs (Fin.castAdd R_tp (win 8)) pass
    ((rRead (win 1) 9 (win 1)).bank_runs y.reg move)
  exact ⟨_,pair.mono (by omega) (by simp [bandPeak,a,Store.size,Store.put])⟩

theorem bandLifetime_runs (work : Worklist s.heap (z::zs)) (cur : (low s).reg 1 = .ptr z.addr)
    (live : Direct.Live x s.heap b) (path : Tagged s.heap (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T) (model : CandidateModels side τ block z)
    (lo : z.lo.vertex ∈ x.lane b) (hi : z.hi.vertex ∈ x.lane b)
    (legal : I.Legal) (src : (x.lane b).map Loc.point = source I K b) :
    ∃ y, bandLifetime.Runs s y (15+bandRate*(1+z.inner.length)) (bandPeak s.heap z.inner.length) ∧
      y.heap = s.heap :=
  bandLifetimeNodes_runs work cur (fun _ m => node live m) path chain model lo hi legal src

theorem tick_runs (regs : Fin R_tp → Word) (work : Worklist u.heap (z::zs))
    (cur : u.reg (win 1) = .ptr z.addr)
    (live : Direct.Live x u.heap b) (path : Tagged u.heap (x.lane b) j)
    (chain : (x.lane b).map (Loc.eval τ) = UpperChain T) (model : CandidateModels side τ block z)
    (lo : z.lo.vertex ∈ x.lane b) (hi : z.hi.vertex ∈ x.lane b)
    (legal : I.Legal) (src : (x.lane b).map Loc.point = source I K b) :
    let next := front (zs.map SiteData.addr)
    ∃ regs', tick.Runs (Banks.store u.reg regs u.heap)
      (Banks.store (u.put (win 1) next).reg regs' u.heap)
      (20+bandRate*(1+z.inner.length)) (bandPeak u.heap z.inner.length) :=
  tickNodes_runs regs work cur (fun _ m => node live m) path chain model lo hi legal src

end Second

end DCH.Unified.Merger.TwoPhaseEngine
