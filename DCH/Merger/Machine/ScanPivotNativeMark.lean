module

public import DCH.Merger.Machine.ScanPivotNativeDirect
import Mathlib.Tactic

/-! A conditional native bridge write uses the two actual ownership fields. It handles a missing predecessor, a missing successor, an ordinary edge and a mixed edge in constant work. -/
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

namespace Mark

def file : File 192 10 where
  image j := match j.val with
    | 0 => 5 | 1 => 0 | 2 => 33 | 3 => 35 | 4 => 4 | 5 => 10
    | 6 => 6 | 7 => 7 | 8 => 8 | _ => 9
  code j := match j.val with
    | 5 => 0 | 0 => 1 | 33 => 2 | 35 => 3 | 4 => 4 | 10 => 5
    | 6 => 6 | 7 => 7 | 8 => 8 | _ => 9
  inverse := by intro i;fin_cases i <;> rfl

def edge : Code :=
  .branch (.equal 0 5) .skip (.seq lookupPartner (putField 0 5 35))

def write : Routine 10 9 := narrow file (edge.code 5)

theorem fit : Fits file (edge.code 5) := by unfold Fits;decide +kernel

def wide (s : Local) : Mem := ⟨s.reg ∘ file.code,s.heap⟩

theorem round (s : Local) : select file (wide s)=s := by
  obtain ⟨r,h⟩ := s
  refine congrArg (fun t => Store.mk t h) ?_
  funext j
  exact congrArg r (file.inverse j)

theorem members (st : Staged m I dir l r A B loc L) : Membership m.heap I loc := by
  intro q hq g
  obtain ⟨_,record⟩ := (st.refs _ (st.mem_visible hq)).1
  have pts : (cells g A B).map Cell.point=I.side g := by
    cases g <;> first | exact st.left | exact st.right
  refine ⟨_,record.shell g,?_⟩
  rw [occurrence_side]
  cases owned : Partners.partner q (cells g A B) with
  | none =>
    simp [ptr]
    intro invalid
    obtain ⟨c,hc,eq⟩ := List.mem_map.mp (pts ▸ invalid)
    have ord : Increasing (cells g A B) := by
      have h := (BaseChain.of_canonical (st.legal.side_canonical g)).increasing
      rw [←pts] at h
      exact (List.pairwise_map (f:=Cell.point) (R:=fun a b : Point => a.1<b.1)).mp h
    rw [←eq,partner_eq ord hc] at owned
    contradiction
  | some c =>
    have hit : c∈cells g A B := List.mem_of_find?_eq_some owned
    have eq := (record.rows g c (by rw [occurrence_side,owned])).1
    have mem := eq ▸ List.mem_map_of_mem (f:=Cell.point) hit
    simpa [ptr] using pts ▸ mem

structure Wrote (s t : Local) (I : Inputs) (loc : Point → ℕ) (prev next : Option Point) : Prop where
  size : t.heap.keys=s.heap.keys
  regs : ∀j : Fin 10,j≠3 → t.reg j=s.reg j
  frame : ∀i f,f≠5 ∨ i∉next.map loc →
    FingerTree.Code.read t.heap i f=FingerTree.Code.read s.heap i f
  hit : ∀q∈next,FingerTree.Code.read t.heap (loc q) 5=some (Publish.encode loc (mixed I prev q))

theorem write_runs {prev next : Option Point} (inc : Membership s.heap I loc)
    (before : ∀q∈prev,q∈I.visible) (after : ∀q∈next,q∈I.visible)
    (nil_ : s.reg 0=.nil) (current : s.reg 1=Publish.encode loc next)
    (from_ : s.reg 2=Publish.encode loc prev) :
    ∃t,write.Runs s t edge.cost s.size ∧ Wrote s t I loc prev next := by
  have lift {v : Mem} (eval : edge.exec (wide s)=some v) : write.Runs s (select file v) edge.cost s.size := by
    have go := runs file _ fit (edge.sound 5 eval).1
    rw [round] at go
    exact go
  have at_ : (wide s).reg 0=Publish.encode loc next := current
  have none_ : (wide s).reg 5=.nil := nil_
  cases next with
  | none =>
    have run := lift (v:=wide s) (by simp [edge,Script.exec,Comparison.target,at_,none_,Publish.encode])
    rw [round] at run
    exact ⟨s,run,rfl,fun _ _ => rfl,fun _ _ _ => rfl,by simp⟩
  | some q =>
    let value := Publish.encode loc (mixed I prev q)
    let t := (wide s).put 35 value
    let u : Mem := {t with heap:=setField t.heap (loc q) 5 value}
    have atQ : (wide s).reg 0=.ptr (loc q) := at_
    have live : loc q∈s.heap.keys := by
      obtain ⟨_,rd,_⟩ := inc _ (after q rfl) false
      exact Retained.read_live rd
    have act : lookupPartner.exec (wide s)=some t :=
      lookupPartner_exec inc (after q rfl) before atQ from_ none_
    have last : (putField 0 5 35).exec t=some u := putField_exec (a:=loc q) atQ live
    have eval : edge.exec (wide s)=some u := by
      simp [edge,Script.exec,Comparison.target,atQ,none_,act,last]
    refine ⟨select file u,lift eval,set_keys ..,?_,?_,?_⟩
    · intro j ne
      fin_cases j <;> first | rfl | exact (ne rfl).elim
    · intro i f ok
      change FingerTree.Code.read (setField s.heap (loc q) 5 value) i f=_
      rw [set_read live]
      have diff : ¬ (i=loc q ∧ f=5) := by
        rcases ok with safe|safe
        · exact fun h => safe h.2
        · simp at safe
          exact fun h => safe h.1.symm
      simp [diff]
    · intro p hp
      obtain rfl := Option.mem_some_iff.mp hp
      change FingerTree.Code.read (setField s.heap _ _ value) _ _=_
      simp [set_read live,value]
end Mark

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
