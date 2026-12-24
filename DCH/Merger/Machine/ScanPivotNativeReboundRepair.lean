module

public import DCH.Merger.Machine.ScanPivotNativeReboundSignal
import Mathlib.Tactic

/-! The survey’s late skip charge vanishes when the two guards enclose one active candidate. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
def repair (d : Bool) : Routine 10 9 := .seq 0 (start_.code 0)
  (.branch (.equal 1 4) Tangent.halt (run d))

theorem install {R : List Point} {mode : Prop} (enable : mode → Window J d U L V left right)
    (p : Swing.Survey J d U L V left R right f F j skipped)
    (old : Law J f) (tab : Table w.heap J loc f)
    (split : J.side d=bounded U L V++V.tail)
    (tag : Marker w.heap dir loc U.dropLast.getLast?) (link : Link w.heap loc V (w.regs 8))
    (stop : right=[] → V=[])
    (st : Staged w J dir l r A B loc seen) (cut : J.visible=left++R++right)
    (blank : Blank w.heap loc R) (nil_ : w.regs 0=.nil)
    (base : w.regs 4=Publish.encode loc left.getLast?) (top : w.regs 5=Publish.encode loc right.head?) :
    let s : Local := ⟨w.regs,w.heap⟩
    ∃t,(repair d).Runs s t (3700+150*j+500*(L.length+R.length+charge mode skipped)) s.size ∧
      ∃k,Writes w.heap k J loc ∧ Table k J loc F ∧ Done s t k J loc (R++right.head?.toList) := by
  let s : Local := ⟨w.regs,w.heap⟩
  obtain ⟨u,ev,f,edge,baseLink⟩ := start_exec st nil_ top link stop
  have first := (start_.sound 0 ev).1
  have cap : start_.cost≤65 := by decide +kernel
  have low := (f.preserved 4 (by decide)).trans base
  cases p with
  | empty none_ end_ =>
    subst right R
    have eq : u.reg 1=u.reg 4 := by simp [edge,low,far,cut]
    have check : (Comparison.equal 1 4).target u=some true := by simp [Comparison.target,eq]
    have tiny : Tangent.halt.Runs u u 0 u.size := ((.skip : Small).sound 0 (s:=u) (t:=u) rfl).1
    have branch := Routine.branch_runs (P:=Tangent.halt) (Q:=run d) check tiny
    rw [f.size] at branch
    refine ⟨u,(Routine.seq_runs 0 first branch).mono (by omega) (by simp),_,Writes.refl _,tab,?_,f.preserved⟩
    have heap : u.heap=w.heap := f.heap
    rw [heap]
    exact Wired.empty w.heap
  | @search arc rest g Q y P T cold_ bad j F far_ part sub seed path shift walk =>
    have cur : u.reg 1=.ptr (loc y) := by rw [edge,far_];rfl
    have ne : u.reg 1≠u.reg 4 := by
      rw [cur,low]
      cases eq : left.getLast? with
      | none => simp [Publish.encode]
      | some z =>
        have pos : J.visible=[]++left++(arc++y::rest) := by simpa using walk.site.cut
        exact fun same => Crossing.apart st pos (List.mem_of_getLast? eq)
          (List.mem_append_right _ List.mem_cons_self) (Word.ptr.inj same.symm)
    obtain ⟨t,go,k,frame,table,res⟩ := run_search seed split path shift walk old (s:=u) (f.heap ▸ tab) st f.heap (fun _ h => blank _ (sub h))
      ((f.preserved 0 (by decide)).trans nil_) cur low ((f.preserved 9 (by decide)).trans st.roots.current) baseLink tag
    have test : (Comparison.equal 1 4).target u=some false := by simp [Comparison.target,ne]
    have branch := Routine.branch_runs (P:=Tangent.halt) (Q:=run d) test go
    rw [f.size] at branch
    refine ⟨t,(Routine.seq_runs 0 first branch).mono ?_ (by simp),_,frame,table,by rw [part];exact res.wired,
      fun j hj => (res.guards j hj).trans (f.preserved j hj)⟩
    have len := congrArg List.length part
    have card : right.head?.toList.length≤1 := by cases right <;> simp
    have bound := Memo.paid (shift.chosen path seed split) walk split
    dsimp only at bound
    simp only [List.length_append,List.length_singleton] at len
    by_cases active : mode
    · obtain ⟨last,empty⟩ := signal (enable active) far_ seed path shift
      simp only [charge,active,last,empty,List.length_nil,↓reduceIte];omega
    · have small : ∀(p : Prop) (xs : List Point),charge p xs≤xs.length := by
        intro p xs;unfold charge;split <;> omega
      have estimate := small (Last J d g left T U.dropLast.getLast?) (clip U.dropLast.getLast? bad)
      rw [show charge mode (cold_++due J d (clip U.dropLast.getLast? bad))=
          (cold_++due J d (clip U.dropLast.getLast? bad)).length from ite_eq_right active,List.length_append]
      omega

theorem repair_runs (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    (view : Tie.Cut I d p L U V) (cut : I.visible=left++p::right)
    (path : Swing.Survey target_ d U L V left fresh_ right f F j skipped)
    (old : Law target_ f) (tab : Table w.heap target_ loc f)
    (split : (target_).side d=bounded U L V++V.tail)
    (tag : Marker w.heap dir loc U.dropLast.getLast?) (link : Link w.heap loc V (w.regs 8))
    (stop : right=[] → V=[]) :
    ∃n : Memory,(repair d).Runs ⟨w.regs,w.heap⟩ ⟨n.regs,n.heap⟩
      (3700+150*j+500*(L.length+(fresh_).length+charge (Special I d p L) skipped)) w.heap.keys.card ∧
      ∃k,Writes w.heap k target_ loc ∧ Table k target_ loc F ∧ Repaired ⟨w.regs,k⟩ n target_ loc := by
  have blank : Blank w.heap loc fresh_ := by
    intro x hx
    obtain ⟨vis,hidden⟩ := List.mem_filter.mp hx
    exact snap.blank _ (upperVertices_subset _ (mem_upperChain.mp vis)) (of_decide_eq_true hidden)
  obtain ⟨t,go,k,frame,table,res⟩ := install
    (mode:=Special I d p L) (fun h => h.view view cut) path old tab split tag link stop snap.staged snap.now blank snap.nil_ snap.lo snap.hi
  exact ⟨⟨t.reg,t.heap⟩,go,_,frame,table,Mark.final_wiring (frame.snapshot snap) legal missing dis res.wired.keys res.guards
    res.wired.frame res.wired.hit⟩



end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
