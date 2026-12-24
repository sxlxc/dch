module

public import DCH.Merger.Machine.ScanPivotNativeForwardMixed
import Mathlib.Tactic

/-! Feed the paper merger's reported handles directly through the native bridge writer. Every channel read and register copy is counted. The final step consumes the surviving right guard, which can be absent. -/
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

namespace Zig.Port
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def next (s : Local) (x : Word) := (s.put 2 (s.reg 1)).put 1 x
def begins (s : Local) := s.put 1 (s.reg 4)
def fee := Mark.edge.cost+6

/-- Costed channel from the merger. The end case also repairs the guard. -/
inductive Feed : Local → List ℕ → Local → ℕ → Prop
  | end_ {s t : Local} (write : Mark.write.Runs (next s (s.reg 5)) t Mark.edge.cost s.size) :
      Feed s [] t fee
  | cons {s t u : Local} {n k : ℕ} {ns : List ℕ} (write : Mark.write.Runs (next s (.ptr n)) t Mark.edge.cost s.size)
      (rest : Feed t ns u k) : Feed s (n::ns) u (fee+k)

def saved (s t : Local) := ∀j : Fin 10,j∈[0,4,5,9] → t.reg j=s.reg j

theorem one (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.visible=left++right) (zero : s.reg 0=.nil)
    (cur : s.reg 1=Publish.encode loc left.getLast?) {word : Word}
    (high : word=Publish.encode loc right.head?) :
    ∃t,Mark.write.Runs (next s word) t Mark.edge.cost s.size ∧
      Wired w.heap t.heap J loc right.head?.toList ∧
      saved s t ∧ t.reg 1=word := by
  have before q (hq : q∈left.getLast?) : q∈J.visible :=
    cut ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hq)
  have after q (hq : q∈right.head?) : q∈J.visible :=
    cut ▸ List.mem_append_right _ (List.mem_of_mem_head? hq)
  obtain ⟨t,act,frame⟩ := Mark.write_runs (s:=next s word)
    (by change Membership s.heap _ _;rw [heap];exact Mark.members st)
    before after zero (by exact high) cur
  refine ⟨t,act,⟨frame.size.trans (congrArg _ heap),?_,?_⟩,?_,frame.regs 1 (by decide)⟩
  · intro i f constraint
    refine (frame.frame i f (constraint.imp_right ?_)).trans
      (congrArg (fun a => FingerTree.Code.read a i f) heap)
    intro off hit
    obtain ⟨q,m,rfl⟩ := Option.mem_map.mp hit
    exact off (List.mem_map_of_mem (Option.mem_toList.mpr m))
  · intro q hq
    exact Mark.at_guard cut frame.hit _ (Option.mem_toList.mp hq)
  · intro j hj
    rw [frame.regs j (by rintro rfl;exact (by decide : (3 : Fin 10)∉[0,4,5,9]) hj)]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl
end Zig.Port

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
