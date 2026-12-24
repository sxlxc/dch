module
public import DCH.Unified.Merger.SpineFront.WashProbe
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Sweep
open ArchivePath Crossing
open FingerTree24Mut (Step)
variable {x : Data} {tab : IncidentTable} {s t : State} {h g k f : Heap}
  {p v : Loc} {flip : Bool} {z : SiteData} {q : Port} {high hit : Bool}

structure Visit where
  port : Port
  high : Bool
  hit : Bool

def active (p : Loc) (flip : Bool) (v : Loc) := flip = true ∨ v ≠ p

def Touch (x : Data) (tab : IncidentTable) (p : Loc) (flip : Bool) (ws : Port → Word)
    (d : Visit) (i : ℕ) :=
  ∃ z ∈ x.both, ws d.port = .ptr z.addr ∧ ∃ v ∈ chosen (z.endAt d.high) d.hit,
    active p flip v ∧ v ∈ x.all ∧ i = (tab v).addr

def Seen (x : Data) (tab : IncidentTable) (p : Loc) (flip : Bool) (ws : Port → Word)
    (ds : List Visit) (i : ℕ) := ∃ d ∈ ds, Touch x tab p flip ws d i

structure Log (x : Data) (tab : IncidentTable) (p : Loc) (flip : Bool) (ws : Port → Word)
    (ds : List Visit) (h g : Heap) : Prop where
  keys : g.keys = h.keys
  read : ∀ i r, h.lookup i = some r → g.lookup i = some
    (if Seen x tab p flip ws ds i then cleaned (sitePorts.map ws) (siteFields false) r else r)

variable {ws : Port → Word} {ds : List Visit} {d : Visit}

theorem Log.same (log : Log x tab p flip ws ds h g) : OffFrame x tab h g := by
  intro i off
  cases e : h.lookup i with
  | none =>
    rw [Finmap.lookup_eq_none,←Finmap.mem_keys,log.keys,Finmap.mem_keys]
    exact Finmap.lookup_eq_none.mp e
  | some r =>
    rw [log.read _ _ e,ite_eq_right]
    rintro ⟨_,_,_,_,_,_,_,_,m,rfl⟩
    exact off _ m rfl

theorem Log.skip (no : ∀ i, ¬Touch x tab p flip ws d i) :
    Log x tab p flip ws [d] h h :=
  ⟨rfl,fun i r rd => by simpa [Seen,no] using rd⟩

theorem Log.cons (a : Log x tab p flip ws ds h g) (b : Log x tab p flip ws [d] g k) :
    Log x tab p flip ws (d :: ds) h k := by
  refine ⟨b.keys.trans a.keys,fun i r lk => ?_⟩
  have eq : Seen x tab p flip ws (d::ds) i ↔
      Seen x tab p flip ws [d] i ∨ Seen x tab p flip ws ds i := by simp [Seen]
  rw [b.read _ _ (a.read _ _ lk),eq]
  split_ifs <;> first | rfl | exact congrArg some (Scrubbing.cleaned_twice ..) | tauto

def finish (flip : Bool) : Step 124 10 :=
  let run := Step.seq (.read 2 6 2) (.seq (.read 2 6 2) (scrubFields (siteFields false)))
  .ifEq 2 0 .skip (if flip then run else .ifEq 2 4 .skip run)

def perform (flip : Bool) (d : Visit) :=
  Step.seq (probe d.port d.high d.hit) (finish flip)

def batch (flip : Bool) : List Visit → Step 124 10
  | [] => .skip
  | d :: ds => .seq (batch flip ds) (perform flip d)

def Work (ps : List Port) : List Visit := ps.flatMap fun j =>
  [⟨j,false,false⟩,⟨j,true,false⟩,⟨j,false,true⟩,⟨j,true,true⟩]

def LaneAccess (x : Data) (tab : IncidentTable) (p : Loc) (flip : Bool) (h : Heap) :=
  ∀ v ∈ x.all, active p flip v → LiveCache h v ∧
    (∃ q, h.lookup v.addr = some q ∧ q 6 = .ptr (tab v).addr) ∧ (tab v).addr ∈ h

end Sweep

end DCH.Unified.Merger.SpineFront
