module

public import DCH.Merger.Machine.ScanPivotNativeForwardSite
import Mathlib.Tactic

/-! Charge the machine's forward loop once per inspected packet candidate and once per new opposing winner. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

variable {Z C : List Point}

def Answer (d : Bool) (s : Local) (loc : Point → ℕ) (b : Point) (W Z C : List Point) :=
  ∃t,(search d).Runs s t (304*(1+W.length+C.length)) s.size ∧ Held s t ∧
    t.reg 1=Publish.encode loc Z.head? ∧
    (Z≠[] → t.reg 4=Publish.encode loc (b::W).getLast?)

theorem Answer.before {W' C' : List Point} (at_ : Cursor s loc b P)
    (ev : (round d).exec s=some t) (stay : Held s t)
    (id : (q::W').getLast?=(b::W).getLast?)
    (fee : W'.length+C'.length+1≤W.length+C.length)
    (tail : Answer d t loc q W' Z C') : Answer d s loc b W Z C := by
  obtain ⟨v,run,f,end_,res⟩ := tail
  have cmp : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,at_.nil_,at_.active]
  have go := Routine.while_step (reg:=0) cmp ((round d).sound 0 ev).1 run
  rw [stay.size] at go
  have bound := ticks d
  exact ⟨v,go.mono (by omega) (by simp),stay.trans f,end_,id ▸ res⟩

theorem Answer.finish (at_ : Cursor s loc b P)
    (ev : (round d).exec s=some t) (stay : Held s t) (no : t.reg 2≠.nil)
    (out : t.reg 1=Publish.encode loc Z.head?) (ans : Z≠[] → t.reg 4=Publish.encode loc (b::W).getLast?) :
    Answer d s loc b W Z C := by
  have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,at_.nil_,at_.active]
  have exit_ : (Comparison.equal 2 0).target t=some false := by
    simp [Comparison.target,stay.nil_,at_.nil_,no]
  have go := Routine.while_step (reg:=0) enter ((round d).sound 0 ev).1 (Routine.while_done exit_)
  rw [stay.size] at go
  have bound := ticks d
  exact ⟨t,go.mono (by omega) (by simp),stay,out,ans⟩

theorem empty (d : Bool) (at_ : Cursor s loc b []) : Answer d s loc b W [] C := by
  let t := s.put 2 (s.reg 4)
  have flag : (Comparison.equal 1 0).target s=some true := by
    simp [Comparison.target,at_.nil_,at_.cand,Publish.encode]
  have ev : (round d).exec s=some t := by rw [round,Script.exec,flag];rfl
  exact Answer.finish at_ ev ⟨rfl,rfl,rfl,rfl⟩ (by simp [t,Store.put,at_.left]) at_.cand (by simp)

theorem found (at_ : Cursor s loc b (x::Q))
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Site J d b [] (x::Z) [] (x::Q)) :
    Answer d s loc b [] (x::Z) [] := by
  obtain ⟨P,cut⟩ := site.source
  obtain ⟨U,V,own⟩ := List.append_of_mem site.old
  obtain ⟨t,frame,pair,_,flag,ev⟩ := at_.seek st heap own cut (site.success st.legal cut)
  have no : ¬More b x V.head? := by
    rintro ⟨q,hq,better⟩
    have mem : q∈J.side (!d) := own ▸ List.mem_append_right _
      (List.mem_cons_of_mem _ (List.mem_of_mem_head? hq))
    exact blocked site.next_edge (Tangent.side_subset _ _ (List.mem_toFinset.mpr mem)) better
  rw [ite_eq_right no] at ev
  exact Answer.finish at_ ev (held frame) (mt flag.mp no) pair.right (fun _ => pair.left)

theorem advance (at_ : Cursor s loc b (x::Q)) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (dis : exclusive J)
    (site : Site J d b (y::W) Z C R)
    (cut : J.side d=P++x::Q) (good : Passes b x Q.head?) :
    ∃t,(round d).exec s=some t ∧ Held s t ∧ Cursor t loc y (x::Q) := by
  obtain ⟨U,V,own⟩ := List.append_of_mem site.old
  obtain ⟨t,frame,pair,cand,flag,ev⟩ := at_.seek st heap own cut good
  obtain ⟨first,adj⟩ := site.follows st.legal own
  have mx : x∈J.side d := cut ▸ List.mem_append_right _ List.mem_cons_self
  have yes_ : More b x V.head? := ⟨y,first,winner adj (Tangent.side_subset _ _ (List.mem_toFinset.mpr mx))
    (distinct dis mx (site.initial _ List.mem_cons_self))⟩
  rw [ite_eq_left yes_] at ev
  rw [first] at cand
  exact ⟨t.put 4 (t.reg 7),ev,(held frame).trans ⟨rfl,rfl,rfl,rfl⟩,
    pair.nil_,flag.mpr yes_,cand,pair.right⟩

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
