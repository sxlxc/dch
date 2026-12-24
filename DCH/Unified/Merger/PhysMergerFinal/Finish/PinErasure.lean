module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinUndoEntry
import Mathlib.Tactic

/-! Erase all observed old pins in a fixed number of instructions without allocating heap space. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init SpineBack
open DisjointCoreCreate.Bridge (Consecutive)
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

namespace PinUndo
open PinCourse DisjointCoreBack.Hull
open FingerTree24Mut (Step)
open CertRefine.Seed (Contains)
variable {x : Data} {d : Bool} {a b u v : Loc} {c : Cut}
  {pre mid vs post raw : List Loc} {r : ℕ} {h : Heap}



variable {idx : Idx} {vs_ : View} {src dst gs : List Idx}
  {h' g : Heap} {i : ℕ} {row : Row} {m n : Reader}

set_option maxRecDepth 16384

def loop (gs : List Idx) : List Idx → Scrub
  | [] => .skip _ _
  | i::src => .seq 0 ((visit i gs).toRoutine 0) (loop gs src)

theorem loop_runs (nil : m.reg 0 = .nil) (same : Same m vs_) (far : Away gs)
    (off : Away src) (avail : Available m.heap vs_ src) :
    ∃ n, (loop gs src).Runs m n ((2*gs.length + 8)*src.length + 1) m.size ∧
      Replay vs_ src gs m.heap n.heap := by
  induction src generalizing m with
  | nil => exact ⟨_,(Routine.skip_runs _).mono (by simp) le_rfl,Replay.empty _ _ _⟩
  | cons j js ih =>
    obtain ⟨y,go,zero,keep,rep⟩ := visit_exec nil same far
      (off _ List.mem_cons_self) (avail _ List.mem_cons_self)
    have next : Available y.heap vs_ js := by
      intro i mi
      rcases avail i (.tail _ mi) with no|⟨k,mk,at_⟩
      · exact .inl no
      exact .inr ⟨_,by rw [←Finmap.mem_keys,rep.keys,Finmap.mem_keys];exact mk,at_⟩
    obtain ⟨n,tail,more⟩ := ih zero keep (fun _ mi => off _ (.tail _ mi)) next
    have no : (visit j gs).allocs = 0 := by simp [visit,Step.allocs,test_space]
    have run := (Step.sound _ 0 go).1
    rw [no] at run
    refine ⟨_,(Routine.seq_runs 0 run tail).mono ?_ (max_le le_rfl run.output_size),rep.cons more⟩
    simp only [List.length_cons,Nat.mul_succ,visit,Step.cost]
    have := test_cost j gs
    omega

def targets := (List.finRange 24).map fun i => eastBank (out (header i))
def bothSamples := ((wing false ++ wing true).map fun j => west (out j)) ++
  (List.finRange 24).flatMap fun i => (section_ i).map fun j => eastBank (out j)

def eraseCost := (2*targets.length + 8)*bothSamples.length + 3
def erase : Scrub := .seq 0 ((Step.clear 0).toRoutine 0) (loop targets bothSamples)

theorem west_far (j : Fin firstCount) : west (out j) ≠ 0 ∧ west (out j) ≠ 1 := by
  constructor <;> intro e
  · have t : 16+j.val = 0 := congrArg Fin.val e;omega
  have t : 16+j.val = 1 := congrArg Fin.val e;omega

theorem east_far (j : Fin otherCount) : eastBank (out j) ≠ 0 ∧ eastBank (out j) ≠ 1 := by
  constructor <;> intro e
  · have t : (firstCount+16)+(16+j.val) = 0 := congrArg Fin.val e;omega
  have t : (firstCount+16)+(16+j.val) = 1 := congrArg Fin.val e;omega

theorem far : Away targets := by
  intro i mi
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mi
  exact east_far _

theorem away : Away bothSamples := by
  intro i mi
  rcases List.mem_append.mp mi with m|m
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact west_far _
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  exact east_far _

theorem erase_replay (avail : Available m.heap m.reg bothSamples) :
    ∃ n, erase.Runs m n eraseCost m.size ∧ Replay m.reg bothSamples targets m.heap n.heap := by
  have clear : (Step.clear 0).exec m = some (m.put 0 Word.nil) := rfl
  have safe : Same (m.put 0 Word.nil) m.reg :=
    fun _ ne _ => Function.update_of_ne ne ..
  obtain ⟨_,go,res⟩ := loop_runs (m:=m.put 0 Word.nil) (by simp [Store.put]) safe far away avail
  exact ⟨_,(Routine.seq_runs 0 (Step.sound _ 0 clear).1 go).mono
    (by unfold eraseCost; simp only [Step.cost];omega) (max_le le_rfl le_rfl),res⟩

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
