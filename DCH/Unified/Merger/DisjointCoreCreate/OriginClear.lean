module
public import DCH.Unified.Merger.DisjointCoreCreate.OriginPop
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

open DCH.JoinDelete.Physical (Directory)
open MergerInit (Piles)
open TieBookWrapper (Name volume)
open Bands
namespace Origins

theorem inputs {d : Directory} {I : Inputs} {f h : Heap} {s : Bank} {x : Data} {u : Name} (m : MarkedState d I f s x u h) : InputsAt I s := by
  intro b
  have src := cursor ((m.body.lanes b).extend (g:=s.heap) (fun _ _ => m.part.read))
  rw [m.sources] at src
  cases b
  · rw [(initial_sources I).1,← show (wide s).reg 2 = front ((x.lane false).map Loc.node) from m.heads 2] at src
    exact src
  rw [(initial_sources I).2,← show (wide s).reg 3 = front ((x.lane true).map Loc.node) from m.heads 3] at src
  exact src


def release : Bands.Code := (MergerInit.Cleanup.clear temps).bank spare

variable {s : Bank} {I : Inputs} {b : Bool} {f : Heap}

theorem release_runs (p : Piles f s.heap (tempHeads s)) :
    ∃ t k, release.Runs s t k s.size ∧ t.heap = f ∧ (∀ i, slot t i = slot s i) ∧
      k+7*f.keys.card ≤ 7*s.size+36 := by
  obtain ⟨u,k,run,hp,keep,cost⟩ := MergerInit.Cleanup.clear_runs temps (s:=wide s) p
  have go := (MergerInit.Cleanup.clear temps).bank_runs (s.extra (R:=35) (K:=spare)) run
  rw [show (wide s).extend (s.extra (R:=35) (K:=spare)) = s from Store.extend_base s] at go
  refine ⟨_,_,go,hp,?_,cost⟩
  intro i
  change (wide (u.extend (s.extra (R:=35) (K:=spare)))).reg (Fin.castAdd 16 i) = _
  unfold wide;rw [Store.base_extend];exact congrFun keep i


/-- Release the staging lists in the presence of newly installed permanent records. -/
theorem release_framed {g a h : Heap} (tmp : Piles f h (tempHeads s))
    (split : TieBookWrapper.Split s.heap a h)
    (eq : g = a ∪ f) :
    ∃ t k, release.Runs s t k s.size ∧ t.heap = g ∧ (∀ i, slot t i = slot s i) ∧
      k+7*g.keys.card ≤ 7*s.size+36 := by
  obtain ⟨z,rfl,sep,p⟩ := tmp.split
  obtain ⟨az,_⟩ := rows_disjoint_union_right.mp split.sep
  have part : s.heap = z ∪ g := by
    rw [split.eq,eq,← Finmap.union_assoc,rows_union_comm az,Finmap.union_assoc]
  apply release_runs
  rw [part]
  exact p.frame (by rw [eq];exact rows_disjoint_union_right.mpr ⟨rows_disjoint_comm az,sep⟩)


def rate := Bands.rate+351

theorem linear {x : Data} {base : Heap} (legal : I.Legal) (input : InputsAt I s) (b : Bool)
    (cross : MergerInit.Retain.Crossings (MergerInit.windows (MergerInit.events I b)))
    (a : MergerInit.Retain.Source (book I x b).C base s.heap)
    (opp : MergerBands.Renew.Cursor base (slot s (src (!b))) (MergerInit.source I (!b))) :
    ∃ t, (stage b).Runs s t (rate*volume I) (s.size+64*volume I) ∧
      Staged x I b s.heap t ∧ Keeps s t 9 := by
  obtain ⟨t,go,out,keep⟩ := stage_runs input b cross a opp
  have time := workBound I b legal
  have src_ := lengths I b
  have es := MergerInit.events_length I b
  have marker : (MergerInit.Ray.stream I b).length ≤ n I b := MergerInit.Sweep.length_markers ..
  have := MergerInit.windows_length (MergerInit.events I b)
  refine ⟨t,go.mono (by unfold rate;rw [Nat.add_mul];unfold volume at *;omega) ?_,out,keep⟩
  unfold space count volume
  omega

end Origins
end DCH.Unified.Merger.DisjointCoreCreate
