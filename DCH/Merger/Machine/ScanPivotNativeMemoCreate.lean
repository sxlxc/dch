module

public import DCH.Merger.Machine.ScanPivotNativeMemoSequence
import Mathlib.Tactic

/-! Creation runs the physical fork and then initializes the reciprocal links in the same heap. The upper level and all public slots survive initialization. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

open History

theorem Writes.chain {cells : List Cell} (edit : Writes h k I loc) (ch : Chain h 1 cells) :
    Chain k 1 cells := by
  induction cells with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨row,lk,base,next,⟨v,live,x,y⟩,tail⟩ := ch
    have keep (i) (u : Fin 9) (safe : u≠7) (a) (read_ : h.lookup i=some a) :
        FingerTree.Code.read k i u=some (a u) := by
      rw [edit.frame _ _ safe];simp [FingerTree.Code.read,read_]
    obtain ⟨b,ref,b0⟩ := fetch (keep c.addr 0 (by decide) _ lk)
    obtain ⟨p,pay,p0⟩ := fetch (keep c.base 0 (by decide) _ live)
    have b1 : b 1=row 1 := by simpa [FingerTree.Code.read,ref] using keep c.addr 1 (by decide) _ lk
    have p1 : p 1=v 1 := by simpa [FingerTree.Code.read,pay] using keep c.base 1 (by decide) _ live
    exact ⟨b,ref,b0.trans base,b1.trans next,⟨p,pay,p0.trans x,p1.trans y⟩,ih tail⟩


theorem Writes.root {node j : ℕ} (edit : Writes h k I loc)
    (old : Stored D dir l r A B I loc h)
    (before : JoinLevel.Root h node dir i j xs) : JoinLevel.Root k node dir i j xs := by
  obtain ⟨reg,v⟩ := old.1.index
  have safe (x) (m : x∈I.points) : node≠loc x := by
    intro eq
    have in_ : x∈(A++B).map Cell.point := by
      rw [List.map_append,v.left,v.right]
      exact List.mem_append.mpr ((Finset.mem_union.mp m).imp List.mem_toFinset.mp List.mem_toFinset.mp)
    have val := (v.refs x in_).2.2.2
    have field : FingerTree.Code.read h node 2=some (.scalar xs.length) := by
      simp [FingerTree.Code.read,before.data,JoinLevel.header]
    rw [eq] at field
    change FingerTree.Code.read h _ _=_ at val
    rw [field] at val
    split at val <;> cases val
  exact ⟨(edit.outside _ safe).trans before.data,
    before.level.forward.copy (fun _ _ => edit.frame _ _ (by decide)),
    before.level.backward.copy (fun _ _ => edit.frame _ _ (by decide)),
    before.level.unique,edit.chain before.level.cells⟩

def create : Routine 16 9 := .seq 0 Init.fork (prepare.bank 6)

variable {S T : Finset Point}

theorem create_runs (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r) :
    let I := inputsAt false S T
    let total := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir u v : ℕ) (out : List Cell)
      (C E : List Cell) (loc : Point → ℕ),
      create.Runs m n (180*total+246) (m.size+3*total+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧
      n.reg 0=head out ∧ n.reg 9=.ptr dir ∧ n.reg 13=.ptr node := by
  obtain ⟨k,node,dir,out,run,root,hull,⟨c⟩,_,_,node_,hd,current,_⟩ := Init.fork_runs m lhs rhs a b leftReg rightReg
  have start_ : (initial c).Valid D m.heap dir c.l c.r :=
    start_session c (hull.points.trans (inputsAt_visible _ _ _).symm)
  obtain ⟨t,go,writes,table,saved,tag⟩ := initialize_runs (s:=Store.base (K:=6) k) c.current current
  let n := t.extend (Store.extra (R:=10) (K:=6) k)
  have init := prepare.bank_runs (Store.extra (R:=10) (K:=6) k) go
  rw [Store.extend_base] at init
  have lengths : c.a.length=A.length ∧ c.b.length=B.length := by
    have h₁ := congrArg List.length (c.ready.left.trans a.points.symm)
    have h₂ := congrArg List.length (c.ready.right.trans b.points.symm)
    simp only [List.length_map] at h₁ h₂
    exact ⟨h₁,h₂⟩
  have fresh := initial_valid start_ writes table
  refine ⟨n,node,dir,c.l,c.r,out,c.a,c.b,_,(Routine.seq_runs 0 run init).mono ?_ ?_,
    writes.root c.current root,⟨writes.chain hull.chain,hull.points,hull.handles⟩,fresh,
    saved.trans hd,tag.trans current,?_⟩
  · omega
  · exact max_le le_rfl run.output_size
  · exact node_

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
