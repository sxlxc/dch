module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinLane
import Mathlib.Tactic

/-! The early read saves the surviving cache candidates on the two sides of the old pivot. -/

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

abbrev wingWidth := 1072
abbrev reverseWidth := 35
abbrev firstCount := wingWidth + wingWidth
abbrev otherCount := 896
abbrev reserve := (firstCount+16) + (otherCount+16)

def wing (east : Bool) : List (Fin firstCount) :=
  (List.finRange wingWidth).map (if east then Fin.natAdd wingWidth else Fin.castAdd wingWidth)

theorem wing_len (east) : (wing east).length = wingWidth := by simp [wing]

theorem wing_unique (east) : (wing east).Nodup := by
  cases east
  · exact (List.nodup_finRange _).map (Fin.castAddEmb wingWidth).injective
  exact (List.nodup_finRange _).map (show Function.Injective (Fin.natAdd wingWidth : Fin wingWidth → Fin (wingWidth+wingWidth)) from by intro i j e; exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val e)))

theorem wing_diff : ∀ i ∈ wing false, ∀ j ∈ wing true, i ≠ j := by
  intro i h j m e
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp m
  have eq : p.val = wingWidth + q.val := congrArg Fin.val e
  omega

def sweep (east : Bool) : Program firstCount :=
  .seq 0 ((Step.seq (.copy 4 1) (step east)).toRoutine 0) (collect east (wing east))

theorem sweep_runs {m : Mem firstCount} (path : Path m.heap east vs)
    (nil : m.reg 0 = .nil) (start : m.reg 4 = .ptr v.addr)
    (move : Advance m.heap east v (Ends.first vs)) :
    ∃ n, (sweep east).Runs m n 23000 m.size ∧ Stays m n (wing east) ∧
      Gathered n.reg (wing east) vs := by
  obtain ⟨w,run,stable,next⟩ := step_exec (m:=m.put 1 (m.reg 4))
    (by simp +decide [Store.put,nil]) (by simp [Store.put,start]) move
  have ev : (Step.seq (.copy 4 1) (step east)).exec m = some w := by
    simp only [Step.exec,Option.bind_some]
    exact run
  have prepare : ((Step.seq (.copy 4 1) (step east)).toRoutine 0).Runs m w 20 m.size := by
    have bill : (Step.seq (R:=firstCount+16) (F:=10) (.copy 4 1) (step east)).cost ≤ 20 :=
      by cases east <;> decide
    have no : (Step.seq (R:=firstCount+16) (F:=10) (.copy 4 1) (step east)).allocs = 0 :=
      by cases east <;> rfl
    exact (Step.sound _ _ ev).1.mono bill (by rw [no];omega)
  have edits : Steady m w := by
    refine ⟨stable.1,?_⟩
    intro i a b c
    exact (stable.2 i a b c).trans (Function.update_of_ne a ..)
  have ny := (edits.2 _ ne01 ne02 ne03).trans nil
  obtain ⟨n,go,kept,got⟩ := collect_runs (edits.1.symm ▸ path) ny next (wing_unique east)
  refine ⟨_,(Routine.seq_runs 0 prepare go).mono (by rw [wing_len]; decide)
    (max_le le_rfl prepare.output_size),⟨kept.1.trans edits.1,?_⟩,got⟩
  intro i a b c off
  exact (kept.2 _ a b c off).trans (edits.2 _ a b c)

def early : Program firstCount := .seq 0
  (.seq 0 (sweep false) (sweep true)) ((Step.read 4 2 4).toRoutine 0)

def Early (x : Data) (d : Bool) (pivot : Loc) (reg : Slot firstCount) :=
  reg 4 = .ptr pivot.cache ∧ ∃ l r, x.lane d = l ++ pivot :: r ∧
    Gathered reg (wing false) (l.filter (visible x)).reverse ∧
    Gathered reg (wing true) (r.filter (visible x))

theorem early_runs {m : Mem firstCount} (l : Links x d m.heap) (cut : x.lane d = pre ++ v::post)
    (guard : ¬scalarTag m.heap v.addr) (prev : ∀ u ∈ pre.getLast?, ¬scalarTag m.heap u.addr)
    (nil : m.reg 0 = .nil) (start : m.reg 4 = .ptr v.addr) :
    ∃ r, early.Runs m ⟨r,m.heap⟩ 46003 m.size ∧ Early x d v r := by
  obtain ⟨n,one,steady,west⟩ := sweep_runs (l.prefixRev cut) nil start (l.west cut (.inr prev))
  have nzero := (steady.2 0 ne01 ne02 ne03 (fun i _ => out_off i (by decide))).trans nil
  have nstart := (steady.2 4 (by decide) (by decide) (by decide)
    (fun i _ => out_off i (by decide))).trans start
  have now : Links x d n.heap := steady.1.symm ▸ l
  obtain ⟨⟨reg,hp⟩,two,kept,right⟩ := sweep_runs
    (now.suffix (pre:=pre++[v]) (raw:=post) (by simpa using cut)) nzero nstart (now.forward cut (.inr (by rwa [steady.1])))
  have same : hp = m.heap := kept.1.trans steady.1
  subst hp
  have prev : ∀ i ∈ wing false, reg (out i) = n.reg (out i) := by
    intro i hi
    exact kept.2 _ (out_off i (k:=1) (by decide)).symm (out_off i (k:=2) (by decide)).symm
      (out_off i (k:=3) (by decide)).symm (fun j hj e => wing_diff _ hi _ hj (out_inj e))
  obtain ⟨_,lk,cache⟩ := (l.loc _ _ _ cut).2.1
  have addr : reg 4 = .ptr v.addr := (kept.2 4 (by decide) (by decide) (by decide)
    (fun i _ => out_off i (by decide))).trans nstart
  let y : Mem firstCount := ⟨reg,m.heap⟩
  have ev : (Step.read 4 2 4).exec y = some (y.put 4 (.ptr v.cache)) := by
    simp [Step.exec,y,addr,lk,cache]
  let r := (y.put 4 (.ptr v.cache)).reg
  have stable (i : Fin firstCount) : r (out i) = reg (out i) :=
    Function.update_of_ne (out_off i (k:=4) (by decide)).symm ..
  have go := Routine.seq_runs 0 (Routine.seq_runs 0 one two) (Step.sound _ 0 ev).1
  refine ⟨r,go.mono (by decide) (max_le (max_le le_rfl one.output_size) le_rfl),
    by simp [r,Store.put],pre,post,cut,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro i mi
    rw [stable,prev i mi]
    exact west.1 _ mi
  · intro v mv
    obtain ⟨i,mi,e⟩ := west.2 _ mv
    exact ⟨_,mi,(stable i).trans ((prev i mi).trans e)⟩
  · intro i mi
    rw [stable]
    exact right.1 _ mi
  intro v mv
  obtain ⟨i,mi,e⟩ := right.2 _ mv
  exact ⟨_,mi,(stable i).trans e⟩

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
