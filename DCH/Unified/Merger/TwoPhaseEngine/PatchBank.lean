module
public import DCH.Unified.Merger.TwoPhaseEngine.Windows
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
  {scan : StageSource r I J K G b flip p xs f}


open TaggedLane ColumnRay MergerBands

def readPatch : Machine :=
  .seq (port 27) (DCH.Unified.JoinDelete.rRead (port 30) 4 (port 30)) TaggedBuild.buildPadded

theorem readTaggedPatch_runs {j : PointerBridgeSearch.Links} {t : State}
    (path : Tagged t.heap (scan.data.lane b) j)
    (src : (scan.data.lane b).map Loc.point = DisjointCore.source J G b) (legal : J.Legal)
    (west : t.reg (port 31) = .ptr scan.patch.west.node)
    (east : t.reg (port 30) = .ptr scan.patch.east.node) :
    ∃ y o q k, readPatch.Runs t y k (t.size+C_col_space*(3+xs.length)) ∧
      Split y.heap o t.heap ∧ Padded y scan.patch.rows q o ∧
      k + reserve (2+xs.length) q ≤ 2 + TaggedBuild.rate*(3+xs.length) := by
  let patch := scan.patch
  have eq : scan.data.lane b = (patch.pre ++ patch.west::patch.fresh) ++ patch.east::patch.post :=
    by simpa using patch.cut
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read path eq
  let u := t.put (port 30) (after patch.post)
  have read : (DCH.Unified.JoinDelete.rRead (port 30) 4 (port 30)).Runs t u 1 t.size :=
    DCH.Unified.JoinDelete.rRead_runs t _ _ _ east lk
  have ptr : (low u).reg 31 = after (patch.rows ++ patch.post) := by
    rw [Fusion.reg_low]
    simp only [u,Store.put,Function.update_of_ne (Fusion.ports (i:=31) (j:=30) (by decide)),west]
    rfl
  have stop : (low u).reg 30 = after patch.post := by rw [Fusion.reg_low];simp [u,Store.put]
  obtain ⟨y,o,q,k,go,_,split,tree,bill⟩ := TaggedBuild.buildPadded_runs (t:=u)
    legal src path patch.contiguous ptr stop
  have len : patch.rows.length = 2+xs.length := patch.length
  rw [len,show 1+(2+xs.length) = 3+xs.length by omega] at go bill
  exact ⟨_,_,_,_,(Routine.seq_runs (port 27) read go).mono le_rfl
    (max_le (Nat.le_add_right ..) le_rfl),split,tree,by omega⟩

variable {scan : ReachableScan D r I J K G u b flip p xs f s}

theorem Exterior.readPatch_runs {a : Slab τ (ofScan scan)} {h g : Heap} {t : State}
    (ext : Exterior a h) (sp : Split t.heap g h) (legal : J.Legal)
    (west : t.reg (port 31) = .ptr scan.patch.west.node)
    (east : t.reg (port 30) = .ptr scan.patch.east.node) :
    ∃ y o q k, readPatch.Runs t y k (t.size+C_col_space*(3+xs.length)) ∧
      Split y.heap o t.heap ∧ Padded y scan.patch.rows q o ∧
      k + reserve (2+xs.length) q ≤ 2 + TaggedBuild.rate*(3+xs.length) := by
  obtain ⟨j,path⟩ := ext.tagged sp b
  exact readTaggedPatch_runs (scan:=ofScan scan) (t:=t) path (ext.lanes b).1 legal west east

abbrev WideState := Store (R_win+R_tp) 10
abbrev WideCode := Routine (R_win+R_tp) 10

def WideAudit (P : WideCode) (s t : WideState) (work peak : ℕ) :=
  ∃ last, P.code last = .halt ∧ ∃ call : P.machine.Call (P.state P.first s) (P.state last t),
    call.time ≤ work ∧ call.space ≤ peak ∧
    ∀ i, (i ∈ s.heap ∨ ∃ u ∈ call.states, i ∈ u.heap) → i ∉ t.heap →
      ∃ u ∈ call.states, Hardware.Releases u i

theorem wide_audit {P : WideCode} {a b : WideState} {k n : ℕ} (run : P.Runs a b k n) :
    WideAudit P a b k n := by
  obtain ⟨last,halt,trace⟩ := run
  obtain ⟨call,time,space⟩ := trace.call halt
  refine ⟨last,halt,call,time,space,?_⟩
  intro i live gone
  apply Hardware.temporary call.exec _ gone
  rcases live with start|seen
  · refine ⟨_,?_,show i ∈ (P.state P.first a).heap from start⟩
    have first {M : PointerMachine} {s t : M.State} {ops states}
        (exec : M.transitions.Execution s ops t states) : s ∈ states := by
      cases exec <;> simp
    exact first call.exec
  exact seen

end DCH.Unified.Merger.TwoPhaseEngine
