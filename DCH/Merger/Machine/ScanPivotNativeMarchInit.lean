module

public import DCH.Merger.Machine.ScanPivotNativeMarchEdge
import Mathlib.Tactic

/-! Initialize the mixed bridge search from the two stable source endpoints. Read the owner of the outer guard and dispatch without inspecting a supplied certificate. -/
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
variable {x y z q : Point} {edge prior : Option Point} {P mid seen : List Point} {t : Local}

def check (d : Bool) : Small :=
  .branch (.equal 4 7) (assign (.copy 1 2)) (load 7 (SharedHandle.side d) 2)

def boot (d : Bool) : Small := .seq (Mark.ends d) (.seq chooseEdge (check d))

structure Prepared (s t : Local) (loc : Point → ℕ) (J : Inputs)
    (L left right : List Point) (d : Bool) : Prop extends Tangent.Frame s t where
  lo : t.reg 1=Publish.encode loc L.head?
  hi : t.reg 8=Publish.encode loc L.getLast?
  edge : t.reg 7=Publish.encode loc (far J right)
  switch_ : t.reg 2=.nil ↔ ∃q,far J right=some q ∧ left.getLast?≠some q ∧ q∉J.side d

theorem check_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (base : s.reg 4=Publish.encode loc left.getLast?)
    (first : s.reg 1=.ptr i) (arg : s.reg 7=Publish.encode loc (far J right))
    (low : ∀q∈left.getLast?,q∈J.visible) (high : ∀q∈far J right,q∈J.visible) :
    ∃t,(check d).exec s=some t ∧ Tangent.Frame s t ∧ t.reg 1=s.reg 1 ∧ t.reg 8=s.reg 8 ∧
      t.reg 7=s.reg 7 ∧ (t.reg 2=.nil ↔ ∃q,far J right=some q ∧ left.getLast?≠some q ∧ q∉J.side d) := by
  have kept (v : Word) : Tangent.Frame s (s.put 2 v) := by
    refine ⟨rfl,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl
  by_cases eq : left.getLast?=far J right
  · have same : s.reg 4=s.reg 7 := by rw [base,arg,eq]
    exact ⟨s.put 2 (s.reg 1),by simp [check,Script.exec,Comparison.target,same,assign,Atom.exec,Assignment.eval],
      kept _,rfl,rfl,rfl,by simp [Store.put,eq,first];intro _ _ h n;contradiction⟩
  have present : far J right≠none := by
    intro none_
    have empty : J.visible=[] := by
      cases right with
      | nil => exact List.getLast?_eq_none_iff.mp none_
      | cons => contradiction
    exact eq (by rw [none_];cases hl : left.getLast? with
      | none => rfl
      | some q => exact False.elim (by simpa [empty] using low q hl))
  obtain ⟨q,hq⟩ := Option.ne_none_iff_exists'.mp present
  have member := high q hq
  rw [hq] at arg eq ⊢
  have ne : s.reg 4≠s.reg 7 := by
    rw [base,arg]
    cases e : left.getLast? with
    | none => simp [Publish.encode]
    | some x =>
      intro bad
      have id := st.unique x (st.mem_visible (low _ e)) q (st.mem_visible member) (Word.ptr.inj bad)
      exact eq (by rw [e,id])
  obtain ⟨v,read,own⟩ := Mark.members st q member d
  have load_ : (load 7 (SharedHandle.side d) 2).exec s=some (s.put 2 v) := load_exec arg (heap ▸ read)
  refine ⟨s.put 2 v,by simp [check,Script.exec,Comparison.target,ne,load_],kept _,rfl,rfl,rfl,?_⟩
  simpa [Store.put,eq] using not_congr own

theorem boot_exec (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (snap : Snapshot D h w dir l r first_ second_ I d p L left right loc)
    (old : I.Legal) (legal : LegalReplace I d p L) (gone : p∉L) (nonempty : L≠[]) :
    let s : Local := ⟨w.regs,w.heap⟩
    ∃t,(boot d).exec s=some t ∧ Prepared s t loc target_ L left right d ∧
      ∃i,Publish.encode loc L.head?=.ptr i ∧ Scratch w.heap i dir := by
  let s : Local := ⟨w.regs,w.heap⟩
  have ne : xs≠[] := fun eq => nonempty (by rw [←update.inserts,eq];rfl)
  obtain ⟨z,ev,heap,lo,hi,_,fixed⟩ := Mark.ends_exec update (List.head?_eq_some_head ne)
    (List.getLast?_eq_some_getLast ne)
  let q := (xs.head ne).point
  have head_ : L.head?=some q := by rw [←update.inserts,List.head?_map,List.head?_eq_some_head ne];rfl
  have last : z.reg 8=Publish.encode loc L.getLast? := by
    rw [←update.inserts,List.getLast?_map,List.getLast?_eq_some_getLast ne]
    exact hi
  have mem : q∈L := List.mem_of_head? head_
  have hit : q∈(target_).points := (Clip.facts update).members q mem
  have at_ : q∈(first_++second_).map Cell.point := by
    rw [List.map_append,snap.staged.left,snap.staged.right]
    exact List.mem_append.mpr ((Finset.mem_union.mp hit).imp List.mem_toFinset.mp List.mem_toFinset.mp)
  have scratch : Scratch w.heap (loc q) dir := ⟨snap.blank _ hit (fun vis => no_prior old legal gone vis mem),
    (snap.staged.refs q at_).2.2.1⟩
  obtain ⟨m,edge,f⟩ := edge_exec (s:=z) (right:=right) snap.staged heap scratch lo
    ((fixed 0 (by decide)).trans snap.nil_) ((fixed 5 (by decide)).trans snap.hi)
    ((fixed 9 (by decide)).trans snap.staged.roots.current)
  have fr := Tangent.Frame.trans (s:=s) (t:=z) ⟨heap,fixed⟩ f.toFrame
  have low : ∀q∈left.getLast?,q∈(target_).visible := fun _ h => snap.now ▸ List.mem_append_left _
    (List.mem_append_left _ (List.mem_of_mem_getLast? h))
  have high : ∀q∈far target_ right,q∈(target_).visible := by
    cases right with
    | nil => exact fun _ h => List.mem_of_mem_getLast? h
    | cons y ys =>
      intro x hx
      have eq : y=x := Option.some.inj hx
      exact eq ▸ (snap.now ▸ List.mem_append_right _ List.mem_cons_self)
  obtain ⟨t,run,g,start,end_,arg,cond⟩ := check_exec (s:=m) (d:=d) snap.staged fr.heap
    ((fr.preserved 4 (by decide)).trans snap.lo)
    (f.lo.trans lo) f.far_ low high
  refine ⟨t,?_,⟨fr.trans g,?_,end_.trans (f.hi.trans last),arg.trans f.far_,cond⟩,loc q,?_,scratch⟩
  · change (Mark.ends d).exec s=some z at ev
    change (boot d).exec s=some t
    simp only [boot,Script.exec,ev,Option.bind_some,edge,run]
  · rw [head_]
    exact start.trans (f.lo.trans lo)
  · rw [head_];rfl

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
