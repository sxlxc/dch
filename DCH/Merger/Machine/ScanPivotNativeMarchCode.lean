module

public import DCH.Merger.Machine.ScanPivotNativeMarchSolve
import Mathlib.Tactic

/-! Encode the local comparison results as a continuation flag. The mixed walk reuses the six arithmetic instructions of the bridge turn while preserving both cursors, the first insertion and the left guard. -/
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

namespace March
variable {x y q : Point} {edge : Option Point} {t : Local}

structure Fixed (s t : Local) : Prop extends Tangent.Frame s t where
  right : t.reg 1=s.reg 1
  cand : t.reg 7=s.reg 7

theorem Fixed.trans {u : Local} (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  ⟨a.toFrame.trans b.toFrame,b.right.trans a.right,b.cand.trans a.cand⟩

theorem Fixed.refl (s : Local) : Fixed s s := ⟨⟨rfl,fun _ _ => rfl⟩,rfl,rfl⟩

theorem Fixed.pair (x y : Point) : Fixed s (Tangent.pairOut s x y false) := by
  refine ⟨⟨rfl,?_⟩,rfl,rfl⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> rfl

def Tests (code : Small) (s : Local) (P : Prop) : Prop :=
  ∃t,code.exec s=some t ∧ Fixed s t ∧ (t.reg 2=.nil ↔ P)

def yes : Small := assign (.clear 2)
def no : Small := assign (.copy 1 2)

theorem accept : Tests yes s True := by
  refine ⟨s.put 2 .nil,rfl,⟨⟨rfl,?_⟩,rfl,rfl⟩,by simp [Store.put]⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> rfl

theorem reject (cur : s.reg 1=.ptr i) : Tests no s False := by
  refine ⟨s.put 2 (s.reg 1),rfl,⟨⟨rfl,?_⟩,rfl,rfl⟩,by simp [Store.put,cur]⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> rfl

theorem check_if {test : Comparison 10} {a b : Small} {P Q : Prop} [Decidable Q]
    (typed : test.target s=some (decide Q))
    (left : Q → Tests a s P) (right : ¬Q → Tests b s P) :
    Tests (.branch test a b) s P := by
  by_cases ok : Q
  · obtain ⟨t,go,f,r⟩ := left ok
    exact ⟨t,by simp [Script.exec,typed,ok,go],f,r⟩
  · obtain ⟨t,go,f,r⟩ := right ok
    exact ⟨t,by simp [Script.exec,typed,ok,go],f,r⟩

theorem Tests.weaken {code : Small} {P Q : Prop}
    (run : Tests code s P) (eq : P↔Q) : Tests code s Q := by rw [←eq];exact run

theorem Tests.after {first second : Small} {P : Prop}
    (run : Tests second t P) (start : first.exec s=some t) (f : Fixed s t) :
    Tests (.seq first second) s P := by
  obtain ⟨u,act,g,eq⟩ := run
  exact ⟨u,by simp only [Script.exec,start,Option.bind_some,act],f.trans g,eq⟩

def orientation (normal : Bool) : Small :=
  .seq Tangent.products (if normal then .branch (.less 6 8) yes no else .branch (.less 8 6) yes no)

structure Args (s : Local) (loc : Point → ℕ) (x q y : Point) : Prop where
  a : Tangent.At s.heap (loc x) x
  b : Tangent.At s.heap (loc q) q
  c : Tangent.At s.heap (loc y) y
  left : s.reg 4=.ptr (loc x)
  cur : s.reg 7=.ptr (loc q)
  right : s.reg 1=.ptr (loc y)

theorem Args.keep (arg : Args s loc x q y) (f : Fixed s t) : Args t loc x q y :=
  ⟨f.heap ▸ arg.a,f.heap ▸ arg.b,f.heap ▸ arg.c,(f.preserved 4 (by decide)).trans arg.left,
    f.cand.trans arg.cur,f.right.trans arg.right⟩

theorem turn_exec (arg : Args s loc x q y) (normal : Bool) :
    Tests (orientation normal) s (if normal then Scan.strictTurn x q y else Scan.strictTurn q x y) := by
  obtain ⟨t,run,frame,cur,cand,forward,reverse⟩ :=
    Tangent.products_both arg.a arg.b arg.c arg.left arg.cur arg.right
  unfold orientation
  refine Tests.after ?_ run ⟨frame,cur,cand⟩
  cases normal
  · exact check_if reverse (fun ok => accept.weaken (by simpa using ok))
      (fun bad => (reject (cur.trans arg.right)).weaken (by simpa using bad))
  · exact check_if forward (fun ok => accept.weaken (by simpa using ok))
      (fun bad => (reject (cur.trans arg.right)).weaken (by simpa using bad))

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
