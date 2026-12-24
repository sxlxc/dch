module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseEnter
import Mathlib.Tactic

/-! Traverse through the final vertex, rewind to the first and expose both endpoints. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}

variable {k : Heap} {t : Mem}

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}


theorem retire_runs (a : State x root h)
    (links : Links h root d (x.cuts d)) (mask : Compressed x h s.heap)
    (lane : x.lane d = pre ++ (l::vs) ++ tail)
    (stop : (l::vs).getLast? = some r) (west : Apart (l::vs) pre) (east : Apart (l::vs) tail)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (tag : s.reg 2 = .ptr root) :
    ∃ t gone cs,
      (retire d).Runs s t (43*((visibleInside (l::vs)).length+gone.length)+20) s.size ∧
      Frame x h root d (l::vs) gone cs t.heap ∧
      t.reg 0 = .ptr l.addr ∧ t.reg 1 = .ptr r.addr ∧ t.reg 2 = .ptr root ∧ t.reg 8 = .nil := by
  obtain ⟨u,p,f,del,keep,n,run,valid,left,cursor,path,bound,fr⟩ :=
    enter_path a links mask lane stop west east lo hi tag
  obtain ⟨v,swept,ok,key,right,heap⟩ := sweep_runs path cursor valid
  subst f
  have mr : r ∈ x.lane d := by
    rw [lane]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_of_getLast? stop))
  have live : r.addr ∈ v.heap := by
    have hit := fr.live mr
    rw [deep,←Finmap.mem_keys,updField_keys,Finmap.mem_keys] at hit
    exact hit
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp live
  let t : Mem := ⟨(v.put 0 (.ptr l.addr)).reg,deep v.heap r⟩
  have act : leave.exec v = some t := by
    simp [leave,Step.exec,right,ok.2.2.1,key,left,rewind,lk,t,deep,updField,Store.put]
  have end_ : (leave.toRoutine 8).Runs v t 4 v.size := (Step.sound _ _ act).1.mono (by decide) le_rfl
  have fs := run.output_size
  have gs := swept.output_size
  exact ⟨t,del,keep,(Routine.seq_runs 8 run (Routine.seq_runs 8 swept end_)).mono
    (by omega) (by omega),fr,rfl,ok.1,ok.2.1,ok.2.2.2⟩

/-- Both boundary tags are explicit. The interior may remain compressed. -/
def openTips : Micro := .seq (.write 0 7 8) (.write 1 7 8)

def exposed (h : Heap) (l r : Loc) :=
  updField (updField h (some l.addr) 7 .nil) (some r.addr) 7 .nil

theorem openTips_runs (left : l.addr ∈ s.heap) (right : r.addr ∈ s.heap)
    (lo : s.reg 0 = .ptr l.addr) (hi : s.reg 1 = .ptr r.addr) (nil : s.reg 8 = .nil) :
    (openTips.toRoutine 8).Runs s ⟨s.reg,exposed s.heap l r⟩ 4 s.size := by
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp left
  let m := updField s.heap (some l.addr) 7 .nil
  have live : r.addr ∈ m := by
    rw [←Finmap.mem_keys]
    simpa [m] using (Finmap.mem_keys.mpr right)
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp live
  have one : (Step.write 0 7 8).exec s = some (⟨s.reg,m⟩ : Mem) := by
    simp [m,Step.exec,lo,nil,lk,updField]
  have act : openTips.exec s = some ⟨s.reg,exposed s.heap l r⟩ := by
    rw [openTips,Step.exec,one,Option.bind_some]
    change _ = some (⟨s.reg,updField m (some r.addr) 7 .nil⟩ : Mem)
    simp [Step.exec,hi,nil,rd,updField]
  exact (Step.sound _ _ act).1.mono (by decide) le_rfl

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse.AdjacentRun
