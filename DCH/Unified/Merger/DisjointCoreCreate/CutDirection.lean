module
public import DCH.Unified.Merger.DisjointCoreCreate.CutInstall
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

open SymbolicCreate
open TieBookWrapper (Split volume)
open Bands (Port slot pin Keeps Generated)
namespace Cuts

def direction (b : Bool) : Bands.Code :=
  .seq (pin 8) (Bands.generate (!b)) (.seq (pin 8) (install b) (clear b))

variable {s t : Bank} {I : Inputs} {f : Heap} {vs : List Loc} {b : Bool}

structure Input (I : Inputs) (s : Bank) (b : Bool) (vs : List Loc) : Prop where
  path : Cuts.path s.heap vs
  cur : slot s (lanePort b) = first vs
  nd : (vs.map Loc.point).Nodup
  sub : ((cutPlan I b).flatMap ends).Sublist (vs.map Loc.point)
  length : vs.length ≤ 8*volume I

theorem direction_runs (legal : I.Legal) (inputs : Bands.InputsAt I s) (a : Input I s b vs) :
    ∃ t, (direction b).Runs s t ((Bands.rate+3700)*volume I) (s.size+416*volume I) ∧
      Copy s.heap t.heap (slot t (dest b)) vs (cutPlan I b) ∧
      ∀ i : Port, i.val < 9 → i ≠ dest b → slot t i = slot s i := by
  obtain ⟨y,one,g,k⟩ := Bands.linear legal inputs (!b)
  obtain ⟨z,two,c,h⟩ := install_runs (b:=b) g a.path
    ((k _ (by cases b <;> decide)).trans a.cur) a.nd a.sub
  obtain ⟨t,j,three,p,keep,budget⟩ := clear_runs g h c
  have ysize := one.output_size
  have zsize := two.output_size
  have le := a.length
  have pos : 1 ≤ volume I := by unfold volume;omega
  change j+7*s.size ≤ _ at budget
  refine ⟨t,(Routine.seq_runs _ one (Routine.seq_runs _ two three)).mono
    (by rw [Nat.add_mul];omega) (by omega),p,?_⟩
  intro i hi ne
  exact (keep i ne).trans ((h _ (by omega)).trans (k _ hi))

theorem Copy.sub {g : Heap} {w : Word} {cs : List SymShortcut}
    (cp : Copy f g w vs cs) : HeapSub f g := by
  obtain ⟨_,_,x,_⟩ := cp.rows
  rw [x.eq];exact fun _ _ => TieBookWrapper.rightRead x.sep

theorem Input.extend (a : Input I s b vs) (sub : HeapSub s.heap t.heap)
    (keep : Keeps s t 4) : Input I t b vs :=
  {a with path := path_mono a.path sub,cur := (keep _ (by cases b <;> decide)).trans a.cur}

theorem input {d : DCH.JoinDelete.Physical.Directory} {x : Data} {u : TieBookWrapper.Name}
    {h : Heap} (m : Merged d I f s x u h) (b : Bool) : Input I s b (x.lane b) := by
  refine ⟨path_mono (path_from (xs:=[]) (m.body.lanes b) rfl) (fun _ _ => m.part.read),
    ?_,unique m b,from_merge m b,?_⟩
  · cases b
    · exact m.heads 0
    exact m.heads 1
  have len := congrArg List.length (m.sources b)
  cases b <;> simp [source,wrap] at len <;> unfold volume <;> omega

end Cuts
end DCH.Unified.Merger.DisjointCoreCreate
