module
public import DCH.Unified.Merger.DisjointCoreFront.RetireIndexed
public import DCH.Unified.Merger.DisjointCoreFront.InitialHits
public import DCH.Unified.Merger.DisjointCoreFront.SharedWall
public import DCH.Unified.Merger.DisjointCoreFront.ShadowAgreement
public import DCH.Unified.Merger.DisjointCoreFront.ReadAffected
public import DCH.Unified.Merger.DisjointCoreFront.Sources
public import DCH.Unified.Merger.DisjointCoreFront.Stage
public import DCH.Unified.Merger.DisjointCoreFront.StageCleared
public import DCH.Unified.Merger.DisjointCoreFront.Owner
public import DCH.Unified.Merger.DisjointCoreFront.Worklist
public import DCH.Unified.Merger.DisjointCoreFront.Inputs
public import DCH.Unified.Merger.DisjointCoreFront.Locate
public import DCH.Unified.Merger.DisjointCoreFront.Exposed
public import DCH.Unified.Merger.DisjointCoreFront.Window
public import DCH.Unified.Merger.DisjointCoreFront.Walk
public import DCH.Unified.Merger.DisjointCoreFront.Probe
public import DCH.Unified.Merger.DisjointCoreFront.Payment
public import DCH.Unified.Merger.DisjointCoreFront.MatchDamage
public import DCH.Unified.Merger.DisjointCoreFront.LostIncident
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

/-!
The neighborhood lookup reads both incident links and shortcut candidates.
A visible vertex has no outgoing bypass and at most two incoming bypasses.
The bounded neighbor searches isolate the pivot before retirement.
The sweep clears owner pairs on an explicitly delimited archive interval.
The probe and walk lemmas account for individual splitter operations.
-/

theorem rays_roundtrip {s : Store R_front 10} {cs : List ℕ}
    (input : Ray.Input s.heap ((wide s).reg 1) ((wide s).reg 0) cs) :
    ∃ t, (Routine.seq ⟨8,by have : 10 ≤ R_front := hregs;omega⟩ materializeRays releaseRays).Runs
      s t (26*cs.length+20) (s.size+cs.length) ∧ t.heap = s.heap := by
  obtain ⟨u,_,one,part,rows,_⟩ := materializeRays_runs input
  obtain ⟨t,two,out⟩ := releaseRays_runs part rows
  rw [List.length_reverse] at two
  exact ⟨_,(Routine.seq_runs _ one two).mono (by omega) (max_le le_rfl one.output_size),out⟩


end DCH.Unified.Merger.DisjointCoreFront
