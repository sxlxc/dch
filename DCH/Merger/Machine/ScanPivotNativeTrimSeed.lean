module

public import DCH.Merger.Machine.ScanPivotNativeTrimState
import Mathlib.Tactic

/-! Select the first upper candidate with a constant number of pointer reads. The program uses the old successor’s handle when the edited side is opposite the starting endpoint. -/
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

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

variable {g : Bool}

def Link (h : Storage) (loc : Point → ℕ) (V : List Point) (x : Word) :=
  (V=[] ∧ x=.nil) ∨ (∃q i,V.head?=some q ∧ x=.ptr i ∧
    FingerTree.Code.read h i 2=some (.ptr (loc q)))

theorem old_link (up : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (eq : post.map Cell.point=V) :
    Link w.heap loc V (w.regs 8) := by
  have pos : cells d first_ second_=pre++xs++post := by cases d <;> rfl
  subst V
  cases post with
  | nil => exact .inl ⟨rfl,up.after_⟩
  | cons c cs =>
    have here : c∈cells d (RemovalModel.chain d A B pre xs (c::cs) false)
        (RemovalModel.chain d A B pre xs (c::cs) true) := pos ▸ List.mem_append_right _ List.mem_cons_self
    exact .inr ⟨c.point,c.addr,rfl,up.after_,
      (up.historical.stable.rows _ (List.mem_map_of_mem (Retained.side_in here))).1⟩

theorem Link.keep (before : Link w.heap loc V (w.regs 8))
    (st : Staged w J dir l r A B loc seen) :
    Link (withMarker w dir loc U).heap loc V ((withMarker w dir loc U).regs 8) := by
  rcases before with ⟨rfl,zero⟩|⟨q,i,hq,pos,read⟩
  · exact .inl ⟨rfl,zero⟩
  · exact .inr ⟨q,i,hq,pos,by simp [withMarker,set_read (key st),read]⟩

theorem right_open (ok : I.Legal) (cut : Tie.Cut I d p L U V)
    (last : I.visible=left++p::[]) : V=[] := by
  by_contra ne
  have top := (lastAt_iff (S:=I.points) (p:=p)).mp (by change I.visible.getLast?=_;simp [last])
  obtain ⟨x,tail,rfl⟩ := List.exists_cons_of_ne_nil ne
  have mem : x∈I.side d := cut.old ▸ List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have high := (top.2 x (Tangent.side_subset _ _ (List.mem_toFinset.mpr mem))).1
  have inc := (BaseChain.of_canonical (ok.side_canonical d)).increasing
  rw [cut.old] at inc
  exact high.not_gt ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 x List.mem_cons_self)

def start_ : Small := .branch (.equal 5 0) (.seq openEnd (assign (.clear 8))) (assign (.copy 5 1))
def select_ (d : Bool) : Small := .seq (load 1 (SharedHandle.side d) 3)
  (.branch (.equal 3 0) (.branch (.equal 8 0) outer (load 8 2 7)) outer)

theorem start_exec (st : Staged w J dir l r A B loc seen)
    (nil_ : w.regs 0=.nil) (top : w.regs 5=Publish.encode loc right.head?)
    (old : Link w.heap loc V (w.regs 8)) (stop : right=[] → V=[]) :
    let s : Local := ⟨w.regs,w.heap⟩
    ∃t,start_.exec s=some t ∧ Tangent.Frame s t ∧ t.reg 1=Publish.encode loc (far J right) ∧
      Link w.heap loc V (t.reg 8) := by
  let s : Local := ⟨w.regs,w.heap⟩
  have zero : s.reg 0=.nil := nil_
  have guard_ : s.reg 5=Publish.encode loc right.head? := top
  cases right with
  | nil =>
    obtain ⟨u,ev,end_,kept⟩ := open_exec (s:=s) st rfl st.roots.current nil_
    refine ⟨u.put 8 .nil,?_,⟨kept.heap,?_⟩,end_,.inl ⟨stop rfl,rfl⟩⟩
    · change start_.exec s=some _
      simp [start_,Script.exec,Comparison.target,zero,guard_,Publish.encode,ev,assign,Atom.exec,Assignment.eval]
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl
      · exact kept.blank
      · exact kept.lo
      · exact kept.hi
      · obtain ⟨_,_,trace⟩ := (openEnd.sound 0 ev).1
        exact trace_reg (M:=(openEnd.code 0).machine) 9 trace (by decide +kernel)
  | cons y ys =>
    refine ⟨s.put 1 (s.reg 5),?_,⟨rfl,?_⟩,guard_,old⟩
    · change start_.exec s=some _
      simp [start_,Script.exec,Comparison.target,zero,guard_,Publish.encode,assign,Atom.exec,Assignment.eval]
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> rfl

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
