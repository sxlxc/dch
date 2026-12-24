module

public import DCH.Merger.Machine.ScanPivotNativeMemoDetach
import Mathlib.Tactic

/-! Installing a new contact first removes the two displaced links. A null left range uses the endpoint itself as the tag. -/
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

variable {f : Mate}

def pairOff : Small := .seq (release 4 0) (.seq (release 1 0)
  (.seq (.atom (.write 1 7 4)) (.atom (.write 4 7 1))))

theorem enroll_put :
    enroll f x y=Function.update (Function.update (detach (detach f x) y) y (some x)) x (some y) := by
  funext q
  by_cases a : q=x
  · simp [enroll,a]
  by_cases b : q=y
  · subst q;simp [enroll,a]
  · simp [enroll,a,b]

theorem pair_exec (old : Law J f) (tab : Table s.heap J loc f)
    (hx : x∈J.points) (hy : y∈J.points)
    (zero : s.reg 0=.nil) (cur : s.reg 1=.ptr (loc y)) (arg : s.reg 4=.ptr (loc x)) :
    ∃t,pairOff.exec s=some t ∧ (∀i,i≠3 → t.reg i=s.reg i) ∧
      Writes s.heap t.heap J loc ∧ Table t.heap J loc (enroll f x y) := by
  obtain ⟨b,ev,bf,bs,bt⟩ := release_exec old tab hx arg zero (by decide) (by decide)
  obtain ⟨c,ev',cf,cs,ct⟩ := release_exec (old.detach hx) bt hy
    ((bf 1 (by decide)).trans cur) ((bf 0 (by decide)).trans zero) (by decide) (by decide)
  have keep (i) (ne : i≠3) := (cf i ne).trans (bf i ne)
  have at_ : c.reg 1=.ptr (loc y) := (keep _ (by decide)).trans cur
  have ptr_ : c.reg 4=.ptr (loc x) := (keep _ (by decide)).trans arg
  let a : Local := {c with heap:=setField c.heap (loc y) 7 (.ptr (loc x))}
  let t : Local := {a with heap:=setField a.heap (loc x) 7 (.ptr (loc y))}
  let F := detach (detach f x) y
  have mid : Table a.heap J loc (Function.update F y (some x)) := ct.put hy (some x)
  have first : (.atom (.write 1 7 4) : Small).exec c=some a := by
    simpa only [ptr_] using store (j:=4) at_ (ct.live hy)
  have second : (.atom (.write 4 7 1) : Small).exec a=some t := by
    have r : a.reg 1=.ptr (loc y) := at_
    simpa only [r] using store (s:=a) (j:=1) ptr_ (mid.live hx)
  refine ⟨t,?_,keep,(bs.trans cs).trans ((Writes.field (ct.live hy) hy).trans
    (Writes.field (mid.live hx) hx)),?_⟩
  · simp only [Script.exec] at first second
    simp only [pairOff,Script.exec,ev,Option.bind_some,ev',first,second]
  · rw [enroll_put];exact mid.put hx (some y)

def tag : Small := .branch (.equal 4 0) (assign (.copy 1 4)) .skip
def untag : Small := .branch (.equal 4 1) (assign (.clear 4)) .skip
def remember : Small := .seq tag (.seq pairOff untag)

theorem remember_exec (old : Law J f) (tab : Table s.heap J loc f)
    (cap : Head J g y P) (vis : y∈J.visible) (arg : Zig.Args s loc left P y) :
    ∃t,remember.exec s=some t ∧ Stayed s t ∧ Zig.Args t loc left P y ∧
      Writes s.heap t.heap J loc ∧ Table t.heap J loc (enroll f (target P y) y) := by
  let x := target P y
  have hy := upperVertices_subset _ (mem_upperChain.mp vis)
  have hx : x∈J.points := by
    unfold x target
    cases eq : P.getLast? with
    | none => exact hy
    | some z => exact Tangent.side_subset _ g (List.mem_toFinset.mpr (cap.members (List.mem_of_getLast? eq)))
  let b := s.put 4 (.ptr (loc x))
  have first : tag.exec s=some b := by
    cases eq : P.getLast? with
    | none => simp [tag,Script.exec,Comparison.target,arg.cand,arg.zero,eq,Publish.encode,assign,Atom.exec,
        Assignment.eval,arg.cur,b,x,target]
    | some z =>
      have t : s.reg 4=.ptr (loc z) := by rw [arg.cand,eq];rfl
      have same : s.put 4 (.ptr (loc z))=s := by rw [←t];cases s;simp [Store.put]
      simp [tag,Script.exec,Comparison.target,arg.zero,eq,t,b,x,target,same]
  obtain ⟨c,go,keep,frame,done_⟩ := pair_exec (s:=b) old tab hx hy arg.zero arg.cur rfl
  have at_ : c.reg 4=.ptr (loc x) := (keep 4 (by decide)).trans rfl
  have cur : c.reg 1=.ptr (loc y) := (keep 1 (by decide)).trans arg.cur
  have held : Stayed s c := ⟨keep _ (by decide),keep _ (by decide),keep _ (by decide)⟩
  have zero := held.nil_.trans arg.zero
  have base := held.base.trans arg.base
  have process : remember.exec s=untag.exec c := by simp only [remember,Script.exec,first,go,Option.bind_some]
  cases eq : P.getLast? with
  | none =>
    have same : x=y := by simp [x,target,eq]
    refine ⟨c.put 4 .nil,?_,⟨held.nil_,held.base,held.far_⟩,⟨zero,cur,by rw [eq];rfl,base⟩,frame,done_⟩
    simp [process,untag,Script.exec,Comparison.target,at_,cur,same,assign,Atom.exec,Assignment.eval]
  | some z =>
    have same : x=z := by simp [x,target,eq]
    have ne : loc x≠loc y := by
      have above := cap.cap
      rw [eq] at above
      exact fun h => above.1.ne (congrArg Prod.fst (same.symm.trans (tab.keys hx hy h)))
    refine ⟨c,?_,held,⟨zero,cur,by rw [eq,at_,same];rfl,base⟩,frame,done_⟩
    simp [process,untag,Script.exec,Comparison.target,at_,cur,ne]

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
