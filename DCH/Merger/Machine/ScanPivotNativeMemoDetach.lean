module

public import DCH.Merger.Machine.ScanPivotNativeMemoRows
import Mathlib.Tactic

/-! Unlink one incident pair with two writes. A marked empty range is a self-link, which uses the same code as a two-handle pair. -/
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

variable {f : Mate} {src nilReg : Fin 10}

def release (src nilReg : Fin 10) : Small :=
  .seq (load src 7 3) (.branch (.equal 3 nilReg) .skip
    (.seq (.atom (.write 3 7 nilReg)) (.atom (.write src 7 nilReg))))

theorem detach_empty (no : f p=none) : detach f p=f := by
  funext q
  by_cases eq : q=p
  · simp [detach,eq,no]
  · simp [detach,eq,no]

theorem detach_ptr (yes_ : f p=some q) :
    detach f p=Function.update (Function.update f q none) p none := by
  funext x
  by_cases a : x=p
  · simp [detach,a]
  by_cases b : x=q
  · subst x;simp [detach,a,yes_]
  · simp [detach,a,b,Ne.symm b,yes_]

theorem store {r j : Fin 10} (cur : s.reg r=.ptr i) (live : i∈s.heap.keys) :
    (.atom (.write r 7 j) : Small).exec s=some {s with heap:=setField s.heap i 7 (s.reg j)} := by
  obtain ⟨_,lk⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (Finmap.mem_keys.mp live))
  simp [Script.exec,Atom.exec,cur,lk,setField]

theorem release_exec (old : Law J f) (tab : Table s.heap J loc f)
    (hp : p∈J.points) (arg : s.reg src=.ptr (loc p)) (zero : s.reg nilReg=.nil)
    (safe : src≠3) (blank : nilReg≠3) :
    ∃t,(release src nilReg).exec s=some t ∧ (∀i,i≠3 → t.reg i=s.reg i) ∧
      Writes s.heap t.heap J loc ∧ Table t.heap J loc (detach f p) := by
  let b := s.put 3 (Publish.encode loc (f p))
  have load_ : (load src 7 3).exec s=some b := load_exec arg (tab.row _ hp)
  have stay (i) (ne : i≠3) : b.reg i=s.reg i := by simp [b,Store.put,ne]
  have nil_ : b.reg nilReg=.nil := (stay _ blank).trans zero
  have at_ : b.reg src=.ptr (loc p) := (stay _ safe).trans arg
  cases eq : f p with
  | none =>
    have check : (Comparison.equal 3 nilReg).target b=some true := by
      rw [Comparison.target,nil_]
      simp [b,Store.put,eq,Publish.encode]
    refine ⟨b,?_,stay,Writes.refl _,by rw [detach_empty eq];exact tab⟩
    simp [release,Script.exec,load_,check]
  | some q =>
    obtain ⟨hq,_⟩ := old.close _ hp _ eq
    have ref : b.reg 3=.ptr (loc q) := by simp [b,Store.put,eq,Publish.encode]
    have check : (Comparison.equal 3 nilReg).target b=some false := by simp [Comparison.target,nil_,ref]
    let c : Local := {b with heap:=setField b.heap (loc q) 7 .nil}
    let t : Local := {c with heap:=setField c.heap (loc p) 7 .nil}
    have first : (.atom (.write 3 7 nilReg) : Small).exec b=some c := by
      simpa only [nil_] using store (j:=nilReg) ref (tab.live hq)
    have mid : Table c.heap J loc (Function.update f q none) := tab.put hq none
    have second : (.atom (.write src 7 nilReg) : Small).exec c=some t := by
      have v : c.reg nilReg=.nil := nil_
      simpa only [v] using store (s:=c) (j:=nilReg) at_ (mid.live hp)
    refine ⟨t,?_,stay,(Writes.field (tab.live hq) hq).trans (Writes.field (mid.live hp) hp),?_⟩
    · simp only [release,Script.exec,load_,Option.bind_some,check,Bool.false_eq_true,↓reduceIte]
      simp only [Script.exec] at first second
      simp only [first,Option.bind_some,second]
    · rw [detach_ptr eq];exact mid.put hp none

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
