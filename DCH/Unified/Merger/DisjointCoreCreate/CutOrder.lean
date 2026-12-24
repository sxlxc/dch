module
public import DCH.Unified.Merger.DisjointCoreCreate.Prepare
public import DCH.Merger.VertexCutArray
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open SymbolicCreate Overlay
namespace Cuts

def ends (c : SymShortcut) := [c.left,c.right]

theorem run_order (xs : List TaggedPoint) :
    ((symCutRun xs).toList.flatMap ends).Sublist xs := by
  match xs with
  | [] | [_] | [_,_] => simp [symCutRun]
  | a::b::c::xs =>
    rw [symCutRun]
    split
    · exact .cons_cons _ (.cons _ (List.singleton_sublist.mpr (List.getLast_mem _)))
    exact List.nil_sublist _

theorem order (gs : List SymGap) (xs : List TaggedPoint) :
    ((symGapScan gs xs).flatMap ends).Sublist xs := by
  induction gs generalizing xs with
  | nil => exact List.nil_sublist _
  | cons g gs ih =>
    let pre := MarkerGap.readWhile (fun p => symLeX (.point p) g.lo) xs
    let run := MarkerGap.readWhile (fun p => symLtX (.point p) g.hi) pre.rest
    have first : pre.taken ++ pre.rest = xs := readWhile_append ..
    have second : run.taken ++ run.rest = pre.rest := readWhile_append ..
    have sub := (run_order run.taken).append (ih run.rest)
    rw [second] at sub
    rw [symGapScan,List.flatMap_append]
    exact sub.trans (first ▸ List.sublist_append_right pre.taken pre.rest)

variable {x : Data} {s : Bank} {I : Inputs} {d : DCH.JoinDelete.Physical.Directory}
  {u : TieBookWrapper.Name} {h f : Heap}

theorem from_merge (m : Merged d I f s x u h) (b : Bool) :
    ((cutPlan I b).flatMap ends).Sublist ((x.lane b).map Loc.point) := by
  rw [m.sources]
  have eq : source I ∅ b = MergerInit.source I b := by
    cases b
    · exact (initial_sources I).1.symm
    exact (initial_sources I).2.symm
  rw [eq]
  exact order ..

theorem unique (m : Merged d I f s x u h) (b : Bool) :
    ((x.lane b).map Loc.point).Nodup := by
  obtain ⟨t,nd,_⟩ := (eval_unique m.legal ((m.sources false).trans (initial_sources I).1)
    ((m.sources true).trans (initial_sources I).2)).exists
  rw [List.map_append,List.nodup_append] at nd
  have sub : ((x.lane b).map (Loc.eval t)).Nodup := by
    cases b
    · exact nd.1
    exact nd.2.1
  rw [show Loc.eval t = TaggedPoint.eval t ∘ Loc.point from rfl,← List.map_map] at sub
  exact sub.of_map _

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
