module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteRun
import Mathlib.Tactic

/-! Repair the rightmost piece, including the case that no point survives. -/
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

namespace Zig.RimDelete
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
def repair (d : Bool) : Routine 10 9 := .seq 0 (start_.code 0)
  (.branch (.equal 1 4) Tangent.halt (run d))

theorem install {R : List Point} (p : Trim.Survey J d U [] [] left R [] skipped)
    (split : J.side d=bounded U [] []++([].tail : List Point))
    (signal_ : (∃b∈left.getLast?,b∈J.side (!d)) ∨ ∀q∈R,q∉J.side d)
    (tag : Marker w.heap dir loc U.dropLast.getLast?) (link : Link w.heap loc [] (w.regs 8))
    (st : Staged w J dir l r A B loc seen) (cut : J.visible=left++R++[])
    (blank : Blank w.heap loc R) (nil_ : w.regs 0=.nil)
    (base : w.regs 4=Publish.encode loc left.getLast?) (top : w.regs 5=Publish.encode loc ([] : List Point).head?) :
    let s : Local := ⟨w.regs,w.heap⟩
    ∃t,(repair d).Runs s t (1620+500*R.length) s.size ∧
      Done s t w.heap J loc (R++([] : List Point).head?.toList) := by
  let s : Local := ⟨w.regs,w.heap⟩
  obtain ⟨u,ev,f,edge,baseLink⟩ := start_exec st nil_ top link (fun _ => rfl)
  have first := (start_.sound 0 ev).1
  have cap : start_.cost≤65 := by decide +kernel
  have low := (f.preserved 4 (by decide)).trans base
  cases p with
  | empty none_ end_ =>
    subst R
    have eq : u.reg 1=u.reg 4 := by simp [edge,low,far,cut]
    have check : (Comparison.equal 1 4).target u=some true := by simp [Comparison.target,eq]
    have tiny : Tangent.halt.Runs u u 0 u.size := ((.skip : Small).sound 0 (s:=u) (t:=u) rfl).1
    have branch := Routine.branch_runs (P:=Tangent.halt) (Q:=run d) check tiny
    rw [f.size] at branch
    refine ⟨u,(Routine.seq_runs 0 first branch).mono (by omega) (by simp),?_,f.preserved⟩
    have heap : u.heap=w.heap := f.heap
    rw [heap]
    exact Wired.empty w.heap
  | @search arc rest g Q y bad far_ part sub seed walk =>
    have cur : u.reg 1=.ptr (loc y) := by rw [edge,far_];rfl
    have ne : u.reg 1≠u.reg 4 := by
      rw [cur,low]
      cases eq : left.getLast? with
      | none => simp [Publish.encode]
      | some z =>
        have pos : J.visible=[]++left++(arc++y::rest) := by simpa using walk.site.cut
        exact fun same => Crossing.apart st pos (List.mem_of_getLast? eq)
          (List.mem_append_right _ List.mem_cons_self) (Word.ptr.inj same.symm)
    obtain ⟨t,go,res⟩ := run_search seed split far_
      (signal_.imp_right fun single q h => single _ (by simpa using (show q∈R++([] : List Point).head?.toList from part ▸ h))) walk st f.heap (fun _ h => blank _ (sub h))
      ((f.preserved 0 (by decide)).trans nil_) cur low ((f.preserved 9 (by decide)).trans st.roots.current) baseLink tag
    have test : (Comparison.equal 1 4).target u=some false := by simp [Comparison.target,ne]
    have branch := Routine.branch_runs (P:=Tangent.halt) (Q:=run d) test go
    rw [f.size] at branch
    refine ⟨t,(Routine.seq_runs 0 first branch).mono ?_ (by simp),by rw [part];exact res.wired,
      fun j hj => (res.guards j hj).trans (f.preserved j hj)⟩
    have len := congrArg List.length part
    have card : ([] : List Point).head?.toList.length≤1 := by simp
    simp only [List.length_append,List.length_singleton] at len
    omega


theorem repair_runs (snap : Snapshot D h w dir l r A B I d p [] left [] loc)
    (legal : LegalReplace I d p []) (missing : p∉(I.replace d p []).points) (dis : exclusive (I.replace d p []))
    (path : Trim.Survey (I.replace d p []) d U [] [] left (I.report (I.replace d p [])) [] skipped)
    (split : (I.replace d p []).side d=bounded U [] []++([].tail : List Point))
    (tag : Marker w.heap dir loc U.dropLast.getLast?) (link : Link w.heap loc [] (w.regs 8))
    (signal_ : (∃b∈left.getLast?,b∈(I.replace d p []).side (!d)) ∨ Boundary.Pure I d p []) :
    ∃n : Memory,(repair d).Runs ⟨w.regs,w.heap⟩ ⟨n.regs,n.heap⟩
      (1620+500*(I.report (I.replace d p [])).length) w.heap.keys.card ∧
      Repaired w n (I.replace d p []) loc := by
  have blank : Blank w.heap loc (I.report (I.replace d p [])) := by
    intro x hx
    obtain ⟨vis,hidden⟩ := List.mem_filter.mp hx
    exact snap.blank _ (upperVertices_subset _ (mem_upperChain.mp vis)) (of_decide_eq_true hidden)
  obtain ⟨t,go,res⟩ := install path split signal_ tag link snap.staged snap.now blank snap.nil_ snap.lo snap.hi
  exact ⟨⟨t.reg,t.heap⟩,go,Mark.final_wiring snap legal missing dis res.wired.keys res.guards
    res.wired.frame res.wired.hit⟩
end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
