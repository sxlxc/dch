module

public import DCH.Merger.Machine.ScanPivotNativeClipFirst
import Mathlib.Tactic

/-! A single guard equality distinguishes a wholly hidden packet. Otherwise the first mixed edge is installed before searching the remaining right run. Both paths keep the same private representation for publication. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Clip
variable {b : Point} {mid : List Point} {g : Bool}

def continue_ : Routine 10 9 := .seq 0 mark Crossing.across
def resolve (chooser : Routine 10 9) : Routine 10 9 :=
  .seq 0 chooser (.branch (.equal 4 8) Tangent.code continue_)

theorem move_snapshot (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (same : Tangent.Frame ⟨w.regs,w.heap⟩ s) :
    Snapshot D h ⟨s.reg,s.heap⟩ dir l r A B I d p L left right loc := by
  have heap : s.heap=w.heap := same.heap
  exact ⟨Crossing.retarget snap.staged (same.preserved 9 (by decide)) (fun _ _ _ => by
      change FingerTree.Code.read s.heap _ _=_
      rw [heap]),snap.bases,snap.old,snap.now,snap.guards,snap.incoming,
    (same.preserved 0 (by decide)).trans snap.nil_,(same.preserved 4 (by decide)).trans snap.lo,
    (same.preserved 5 (by decide)).trans snap.hi,by simpa [heap] using snap.keep,by simpa [heap] using snap.blank⟩

theorem empty_case (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (gone : p∉(target_).points) (dis : exclusive target_)
    (picked : Picked ⟨w.regs,w.heap⟩ s loc left [])
    (one : ∀q∈fresh_++right.head?.toList,q∈(target_).side g) :
    ∃n : Memory,Tangent.code.Runs s ⟨n.regs,n.heap⟩ (132+76*(fresh_).length) s.size ∧
      Repaired w n target_ loc := by
  obtain ⟨n,run,fixed⟩ := Tangent.repair (move_snapshot snap picked.toFrame) legal gone dis ⟨g,one⟩
  have heap : s.heap=w.heap := picked.heap
  refine ⟨n,run,fixed.size.trans (congrArg _ heap),
    (fun _ hj => (fixed.guards _ hj).trans (picked.preserved _ hj)),?_,fixed.installed⟩
  intro i f safe
  exact (fixed.frame i f safe).trans (congrArg (fun h => FingerTree.Code.read h i f) heap)

theorem nonempty_case (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (gone : p∉(target_).points) (dis : exclusive target_)
    (picked : Picked ⟨w.regs,w.heap⟩ s loc left mid)
    (report : fresh_=mid++arc) (ne : mid≠[]) (first : ∀q∈mid,q∈(target_).side d)
    (one : ∀q∈arc++right.head?.toList,q∈(target_).side g) :
    ∃n : Memory,continue_.Runs s ⟨n.regs,n.heap⟩ (170+76*(fresh_).length) s.size ∧
      Repaired w n target_ loc := by
  have cut : (target_).visible=left++mid++arc++right := by simp [snap.now,report]
  obtain ⟨m,start,write⟩ := mark_runs (right:=arc++right) snap.staged dis (by simpa using cut) first picked ne snap.nil_ snap.lo
  have same := Crossing.retarget (m:=m) snap.staged (write.guards 9 (by decide)) (fun _ _ ne => write.frame _ _ (.inl ne))
  obtain ⟨n,run,bound⟩ := Crossing.across_runs same dis cut one ((write.guards 0 (by decide)).trans snap.nil_)
    write.last (by simp [ne]) ((write.guards 5 (by decide)).trans snap.hi)
  rw [write.size] at run
  have size : s.size=w.heap.keys.card := picked.size
  refine ⟨n,(Routine.seq_runs 0 start run).mono ?_ (by simp [size]),
    Crossing.completed snap legal gone dis report first (fun _ h => one _ (List.mem_append_left _ h)) write bound⟩
  rw [report,List.length_append]
  omega

theorem repair_with {cost : ℕ} {chooser : Routine 10 9}
    (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (gone : p∉(target_).points) (dis : exclusive target_)
    (report : fresh_=mid++arc)
    (computed : let s : Local := ⟨w.regs,w.heap⟩
                ∃t,chooser.Runs s t cost s.size ∧ Picked s t loc left mid)
    (first : ∀q∈mid,q∈(target_).side d)
    (one : ∀q∈arc++right.head?.toList,q∈(target_).side g) :
    ∃n : Memory,(resolve chooser).Runs ⟨w.regs,w.heap⟩ ⟨n.regs,n.heap⟩
      (172+cost+76*(fresh_).length) w.heap.keys.card ∧ Repaired w n target_ loc := by
  obtain ⟨s,sweep_,picked⟩ := computed
  have low : s.reg 4=Publish.encode loc left.getLast? := (picked.preserved 4 (by decide)).trans snap.lo
  have size : s.size=w.heap.keys.card := picked.size
  by_cases ne : mid=[]
  · subst mid
    have eq : (Comparison.equal 4 8).target s=some true := by simp [Comparison.target,low,picked.winner]
    obtain ⟨n,run,out⟩ := empty_case snap legal gone dis picked (g:=g) (by simpa [report] using one)
    have branch := Routine.branch_runs (P:=Tangent.code) (Q:=continue_) eq run
    exact ⟨n,(Routine.seq_runs 0 sweep_ branch).mono (by omega) (by rw [size];simp [Store.size]),out⟩
  · have different : s.reg 4≠s.reg 8 := by
      rw [low,picked.winner,List.getLast?_append_of_ne_nil _ ne,List.getLast?_eq_some_getLast ne]
      cases e : left.getLast? with
      | none => simp [Publish.encode]
      | some z =>
        have cut : (target_).visible=([]++left)++(mid++arc++right) := by simp [snap.now,report]
        exact fun eq => Crossing.apart snap.staged cut (List.mem_of_getLast? e)
          (List.mem_append_left _ (List.mem_append_left _ (List.getLast_mem ne))) (Word.ptr.inj eq)
    have eq : (Comparison.equal 4 8).target s=some false := by simp [Comparison.target,different]
    obtain ⟨n,run,out⟩ := nonempty_case snap legal gone dis picked report ne first one
    have branch := Routine.branch_runs (P:=Tangent.code) (Q:=continue_) eq run
    exact ⟨n,(Routine.seq_runs 0 sweep_ branch).mono (by omega) (by rw [size];simp [Store.size]),out⟩

theorem repair {chooser : Routine 10 9}
    (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (gone : p∉(target_).points) (dis : exclusive target_)
    (report : fresh_=mid++arc)
    (computed : let s : Local := ⟨w.regs,w.heap⟩
                ∃t,chooser.Runs s t (40+82*L.length) s.size ∧ Picked s t loc left mid)
    (first : ∀q∈mid,q∈(target_).side d)
    (one : ∀q∈arc++right.head?.toList,q∈(target_).side g) :
    ∃n : Memory,(resolve chooser).Runs ⟨w.regs,w.heap⟩ ⟨n.regs,n.heap⟩
      (212+82*L.length+76*(fresh_).length) w.heap.keys.card ∧ Repaired w n target_ loc := by
  obtain ⟨n,run,out⟩ := repair_with snap legal gone dis report computed first one
  exact ⟨n,run.mono (by omega) le_rfl,out⟩

end Clip

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
