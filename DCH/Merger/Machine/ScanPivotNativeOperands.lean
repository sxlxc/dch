module

public import DCH.Merger.Machine.ScanPivotNativeSlope
import Mathlib.Tactic

/-! Read geometric operands through their actual handles. A difference needs two dereferences per operand. Only registers two and three and the chosen arithmetic destination are updated. -/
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

namespace Tangent

variable {q b : Point} {j k' : Fin 10}

def At (h : Storage) (i : ℕ) (p : Point) : Prop :=
  ∃a row,FingerTree.Code.read h i 0=some (.ptr a) ∧ h.lookup a=some row ∧
    row 0=.scalar p.1 ∧ row 1=.scalar p.2

theorem fields (st : Staged w J dir l r A B loc L) (hq : q∈J.points) :
    At w.heap (loc q) q := by
  have mem : q∈(A++B).map Cell.point := by
    rw [List.map_append,st.left,st.right]
    exact List.mem_append.mpr ((Finset.mem_union.mp hq).imp List.mem_toFinset.mp List.mem_toFinset.mp)
  obtain ⟨a,valid⟩ := (st.refs _ mem).1
  obtain ⟨g,c,owned,base⟩ := valid.owned
  obtain ⟨pt,_,row,lk,x,y⟩ := valid.rows g c owned
  exact ⟨a,row,valid.primary,base ▸ lk,pt ▸ x,pt ▸ y⟩

def coordinate (q : Point) (y : Bool) := if y then q.2 else q.1

def pair (i j : Fin 10) (y : Bool) : Small :=
  let f := if y then 1 else 0
  ops [.read i 0 2,.read j 0 3,.read 2 f 2,.read 3 f 3]

def pairOut (s : Local) (p q : Point) (y : Bool) :=
  (s.put 2 (.scalar (coordinate p y))).put 3 (.scalar (coordinate q y))

theorem pair_exec {i j : Fin 10} {a b : ℕ}
    (ha : At s.heap a p) (hb : At s.heap b q)
    (x : s.reg i=.ptr a) (z : s.reg j=.ptr b) (ne : j≠2) (y : Bool) :
    (pair i j y).exec s=some (pairOut s p q y) := by
  obtain ⟨u,h,ar,ak,ax,ay⟩ := ha
  obtain ⟨v,g,br,bk,bx,by_⟩ := hb
  obtain ⟨a',ka,fa⟩ := fetch ar
  obtain ⟨b',kb,fb⟩ := fetch br
  cases y <;> simp [pair,ops,Script.exec,Atom.exec,Store.put,x,z,ne,ka,kb,fa,fb,ak,bk,
    ax,ay,bx,by_,pairOut,coordinate,Function.update] <;>
    funext n <;> simp [Function.update] <;> split_ifs <;> rfl

def diff (i j dst : Fin 10) (y : Bool) : Small :=
  .seq (pair i j y) (assign (.arithmetic .sub 2 3 dst))

def diffOut (s : Local) (p q : Point) (dst : Fin 10) (y : Bool) :=
  (pairOut s p q y).put dst (.scalar (coordinate p y-coordinate q y))

theorem diff_exec {i j : Fin 10} {a b : ℕ}
    (ha : At s.heap a p) (hb : At s.heap b q)
    (x : s.reg i=.ptr a) (z : s.reg j=.ptr b) (ne : j≠2) (dst : Fin 10) (y : Bool) :
    (diff i j dst y).exec s=some (diffOut s p q dst y) := by
  simp [diff,Script.exec,pair_exec ha hb x z ne,assign,Atom.exec,Assignment.eval,diffOut,
    pairOut,Store.put,Arithmetic.eval]

end Tangent

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
