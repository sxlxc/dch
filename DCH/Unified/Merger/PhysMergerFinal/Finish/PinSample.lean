module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinStep
import Mathlib.Tactic

/-! Record a bounded prefix of cache addresses while retaining the input heap. -/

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


variable {s g : Heap} {east : Bool} {next_ : Word}


variable {W : ℕ} {m n : Mem W} {k : Reg W} {is : List (Fin W)} {i : Fin W}

def sample (east : Bool) (i : Fin W) : Op W :=
  .ifEq 1 0 (.clear (out i)) (.seq (.read 1 2 (out i)) (step east))

def Stays (m n : Mem W) (is : List (Fin W)) :=
  n.heap = m.heap ∧ ∀ k : Reg W, k ≠ 1 → k ≠ 2 → k ≠ 3 → (∀ i ∈ is, k ≠ out i) → n.reg k = m.reg k

def Gathered (r : Slot W) (is : List (Fin W)) (vs : List Loc) :=
  (∀ i ∈ is, r (out i) = .nil ∨ ∃ v ∈ vs, r (out i) = .ptr v.cache) ∧
  ∀ v ∈ vs.take is.length, ∃ i ∈ is, r (out i) = .ptr v.cache

theorem sample_runs (i : Fin W) (path : Path m.heap east vs) (nil : m.reg 0 = .nil)
    (cur : m.reg 1 = Ends.first vs) :
    ∃ n, ((sample east i).toRoutine 0).Runs m n 20 m.size ∧ Stays m n [i] ∧
      n.reg 1 = Ends.first vs.tail ∧ n.reg (out i) = optPtr (vs.head?.map Loc.cache) := by
  have cost : (sample east i).cost ≤ 20 := by cases east <;> simp [sample,step,Step.cost]
  have no : (sample east i).allocs = 0 := by cases east <;> rfl
  have one : (1 : Reg W) ≠ out i := out_off i (show 1 < 16 by decide)
  have two : (2 : Reg W) ≠ out i := out_off i (show 2 < 16 by decide)
  have three : (3 : Reg W) ≠ out i := out_off i (show 3 < 16 by decide)
  have zero : (0 : Reg W) ≠ out i := out_off i (show 0 < 16 by decide)
  cases vs with
  | nil =>
    change m.reg 1 = .nil at cur
    have run : (sample east i).exec m = some (m.put (out i) .nil) := by
      simp [sample,Step.exec,cur,nil]
    have go := (Step.sound _ 0 run).1
    rw [no] at go
    refine ⟨_,go.mono cost le_rfl,⟨rfl,?_⟩,?_,?_⟩
    · intro k _ _ _ off
      exact Function.update_of_ne (off i List.mem_cons_self) ..
    · exact (Function.update_of_ne one ..).trans cur
    exact Function.update_self ..
  | cons v vs =>
    change m.reg 1 = .ptr v.addr at cur
    obtain ⟨⟨_,lk,e⟩,move⟩ := path [] v vs rfl
    let t := m.put (out i) (.ptr v.cache)
    have nil' : t.reg 0 = .nil := (Function.update_of_ne zero ..).trans nil
    have cur' : t.reg 1 = .ptr v.addr := (Function.update_of_ne one ..).trans cur
    obtain ⟨y,run,steady,next⟩ := step_exec nil' cur' move
    have ev : (sample east i).exec m = some y := by
      simp [sample,Step.exec,cur,nil,lk,e]
      exact run
    have go := (Step.sound _ 0 ev).1
    rw [no] at go
    refine ⟨_,go.mono cost le_rfl,⟨steady.1,?_⟩,next,?_⟩
    · intro k a b c off
      exact (steady.2 k a b c).trans (Function.update_of_ne (off i List.mem_cons_self) ..)
    exact (steady.2 _ one.symm two.symm three.symm).trans (Function.update_self ..)

def collect (east : Bool) : List (Fin W) → Program W
  | [] => .skip _ _
  | i::is => .seq 0 ((sample east i).toRoutine 0) (collect east is)

theorem collect_runs (path : Path m.heap east vs) (nil : m.reg 0 = .nil)
    (cur : m.reg 1 = Ends.first vs) (nd : is.Nodup) :
    ∃ n, (collect east is).Runs m n (21*is.length+1) m.size ∧ Stays m n is ∧ Gathered n.reg is vs := by
  induction is generalizing vs m with
  | nil =>
    exact ⟨_,(Routine.skip_runs m).mono (by simp) le_rfl,⟨rfl,fun _ _ _ _ _ => rfl⟩,by simp [Gathered]⟩
  | cons i is ih =>
    obtain ⟨y,one,kept,move,word⟩ := sample_runs i path nil cur
    have path' : Path y.heap east vs.tail := by
      rw [kept.1]
      cases vs with
      | nil => exact path
      | cons v vs => exact path.tail
    have ny := (kept.2 0 ne01 ne02 ne03
      (fun j _ => out_off j (show 0 < 16 by decide))).trans nil
    obtain ⟨n,many,more,rest⟩ := ih path' ny move (List.nodup_cons.mp nd).2
    have out' : n.reg (out i) = optPtr (vs.head?.map Loc.cache) := by
      refine (more.2 _ (out_off i (k:=1) (show 1 < 16 by decide)).symm
        (out_off i (k:=2) (show 2 < 16 by decide)).symm
        (out_off i (k:=3) (show 3 < 16 by decide)).symm ?_).trans word
      exact fun j mj eq => (List.nodup_cons.mp nd).1 (out_inj eq ▸ mj)
    refine ⟨_,(Routine.seq_runs 0 one many).mono (by simp only [List.length_cons];omega)
      (max_le le_rfl one.output_size),⟨more.1.trans kept.1,?_⟩,?_,?_⟩
    · intro k a b c off
      exact (more.2 _ a b c (fun _ m => off _ (.tail _ m))).trans
        (kept.2 _ a b c (fun j m => off j (List.mem_cons.mpr (.inl (List.mem_singleton.mp m)))))
    · intro j mj
      rcases List.mem_cons.mp mj with rfl|mj
      · cases vs with
        | nil => exact .inl out'
        | cons v _ => exact .inr ⟨v,List.mem_cons_self,out'⟩
      exact (rest.1 _ mj).imp_right fun ⟨v,mv,e⟩ => ⟨v,List.mem_of_mem_tail mv,e⟩
    intro v mv
    cases vs with
    | nil => simp at mv
    | cons u vs =>
      rw [List.length_cons,List.take_succ_cons,List.mem_cons] at mv
      rcases mv with rfl|mv
      · exact ⟨_,List.mem_cons_self,out'⟩
      obtain ⟨j,mj,e⟩ := rest.2 _ mv
      exact ⟨_,.tail _ mj,e⟩

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
