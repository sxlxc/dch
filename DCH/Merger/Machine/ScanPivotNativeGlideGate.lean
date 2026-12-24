module

public import DCH.Merger.Machine.ScanPivotNativeGlideCommit
import Mathlib.Tactic

/-! Entry uses just the visible successor and its stored ownership mark. Terminal and mixed-source guards bypass the climb. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

def inspectRight (d : Bool) : Small := .seq (assign (.clear 2)) (.seq (load 0 6 4)
  (.branch (.equal 2 4) (assign (.clear 3)) (load 4 (SharedHandle.side d) 3)))
def prepass (d : Bool) : Routine 10 9 :=
  .seq 0 ((inspectRight d).code 0) (.branch (.equal 2 3) Tangent.halt (commit (!d)))

def Same (I : Inputs) (d : Bool) (right : List Point) := ∃y∈right.head?,y∈I.side d

theorem inspectRight_exec (d : Bool) (init : Stored D dir l r A B I loc s.heap)
    (arg : s.reg 0=.ptr (loc p)) (cut : I.visible=left++p::right) :
    ∃b,(inspectRight d).exec s=some b ∧ b.heap=s.heap ∧ b.reg 0=s.reg 0 ∧ b.reg 1=s.reg 1 ∧
      b.reg 9=s.reg 9 ∧ b.reg 4=Publish.encode loc right.head? ∧
      (Comparison.equal 2 3).target b=some (decide (¬Same I d right)) := by
  have link := init.1.neighbors
  rw [cut,List.map_append,List.map_cons] at link
  have next_ : FingerTree.Code.read s.heap (loc p) 6=some (Publish.encode loc right.head?) := by
    simpa [name,Publish.encode,Option.map_map,Function.comp_def] using link.guards.2
  let a := s.put 2 .nil
  let m := a.put 4 (Publish.encode loc right.head?)
  have first : (assign (.clear 2)).exec s=some a := rfl
  have step : (load 0 6 4).exec a=some m := load_exec arg next_
  cases right with
  | nil =>
    have check : (Comparison.equal 2 4).target m=some true := rfl
    refine ⟨m.put 3 .nil,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
    · simp only [inspectRight,Script.exec,first,step,Option.bind_some,check,↓reduceIte];rfl
    · simp [Comparison.target,m,a,Store.put,Same]
  | cons y tail_ =>
    obtain ⟨reg,es,ready,align_⟩ := init.1.expose
    have vis : y∈I.visible := by simp [cut]
    obtain ⟨tag,read,mark⟩ := ready_members ready _ vis d
    rw [align_ _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp vis)))] at read
    have check : (Comparison.equal 2 4).target m=some false := rfl
    have last : (load 4 (SharedHandle.side d) 3).exec m=some (m.put 3 tag) :=
      load_exec (i:=loc y) rfl read
    refine ⟨m.put 3 tag,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
    · simp [inspectRight,Script.exec,first,step,check,last]
    · simp [Comparison.target,m,a,Store.put,Same,←mark,eq_comm]

theorem was_exclusive (away : p∉I.side (!d)) (dis : exclusive target_) : exclusive I := by
  apply Finset.disjoint_left.mpr
  intro q h k
  have left_ : q∈I.side false := List.mem_toFinset.mp h
  have right_ : q∈I.side true := List.mem_toFinset.mp k
  have ne : q≠p := by
    rintro rfl
    cases d
    · exact away right_
    · exact away left_
  exact distinct dis (keep_side (d:=d) (L:=L) left_ ne) (keep_side right_ ne) rfl

theorem advance_guard (cut : I.visible=left++p::right) (at_ : y∈right.head?) :
    y∈I.visible ∧ p.1<y.1 := by
  have inc := upperChain_increasing I.points
  change List.Pairwise _ I.visible at inc
  rw [cut] at inc
  have hy := List.mem_of_mem_head? at_
  exact ⟨cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy),
    (List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ hy⟩

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
