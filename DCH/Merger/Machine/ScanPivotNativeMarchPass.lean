module

public import DCH.Merger.Machine.ScanPivotNativeMarchDecision
import Mathlib.Tactic

/-! One machine iteration either retreats the packet cursor, advances the opposing cursor, or freezes the winning handle. The saved endpoint and the left guard survive all three branches. -/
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

structure Held (s t : Local) : Prop where
  heap : t.heap=s.heap
  nil_ : t.reg 0=s.reg 0
  base : t.reg 5=s.reg 5
  first : t.reg 9=s.reg 9

theorem held (f : Tangent.Frame s t) : Held s t :=
  ⟨f.heap, f.preserved 0 (by decide),f.preserved 5 (by decide),f.preserved 9 (by decide)⟩

theorem Held.trans {v : Local} (a : Held s t) (b : Held t v) : Held s v :=
  ⟨b.heap.trans a.heap,b.nil_.trans a.nil_,b.base.trans a.base,b.first.trans a.first⟩

theorem Held.size (a : Held s t) : t.size=s.size := congrArg (fun h => h.keys.card) a.heap

def retreat : Small := .branch (.equal 7 0)
  (.seq (assign (.copy 5 4)) no) (.seq (assign (.copy 7 4)) yes)

def body (d : Bool) : Routine 10 9 :=
  .seq 0 ((trial d).code 0) (.branch (.equal 2 0) inspectPrev (retreat.code 0))
def bodyCost (d : Bool) := (trial d).cost+1+(1+inspectCost)

def tip (edge : Option Point) (P : List Point) :=
  if P=[] then edge else P.getLast?

theorem retreat_exec (nil_ : s.reg 0=.nil) (cur : s.reg 1=.ptr (loc y))
    (lo : s.reg 5=Publish.encode loc edge) (cand : s.reg 7=Publish.encode loc P.getLast?) :
    ∃t,retreat.exec s=some t ∧ Held s t ∧ t.reg 1=s.reg 1 ∧
      t.reg 4=Publish.encode loc (tip edge P) ∧ (t.reg 2=.nil ↔ P≠[]) := by
  cases P using List.reverseRecOn with
  | nil =>
    refine ⟨(s.put 4 (s.reg 5)).put 2 (s.reg 1),?_,⟨rfl,rfl,rfl,rfl⟩,rfl,lo,?_⟩
    · simp [retreat,no,Script.exec,Comparison.target,cand,nil_,Publish.encode,assign,Atom.exec,
        Assignment.eval,Store.put]
    · simp [Store.put,cur]
  | append_singleton P x =>
    refine ⟨(s.put 4 (s.reg 7)).put 2 .nil,?_,⟨rfl,rfl,rfl,rfl⟩,rfl,?_,by simp [Store.put]⟩
    · simp [retreat,yes,Script.exec,Comparison.target,cand,nil_,Publish.encode,assign,Atom.exec,
        Assignment.eval,Store.put]
    · simp [Store.put,tip,cand]

variable {k : ℕ}
structure Entry (s : Local) (loc : Point → ℕ) (L : List Point)
    (edge : Option Point) (P : List Point) (y : Point) : Prop where
  nil_ : s.reg 0=.nil
  base : s.reg 5=Publish.encode loc edge
  first : s.reg 9=Publish.encode loc L.head?
  cursor : s.reg 1=.ptr (loc y)
  cand : s.reg 4=Publish.encode loc (tip edge P)
  flag : s.reg 2=.nil ↔ P≠[]

theorem Entry.enter (pos : Entry s loc L edge (P++[x]) y) :
    (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,pos.nil_,pos.flag]

theorem Entry.trial (pos : Entry s loc L edge (P++[x]) y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (base : ∀z∈edge,z∈J.points) (mem : y∈J.visible) (spine : PacketSpine w.heap J d loc L)
    (prefix_ : ∃tail,L=(P++[x])++tail) :
    ∃t, (March.trial d).exec s=some t ∧ Tangent.Frame s t ∧ Pair t loc x y ∧
      t.reg 7=Publish.encode loc P.getLast? ∧ (t.reg 2=.nil ↔ Good edge P.getLast? x y) := by
  obtain ⟨tail,cut⟩ := prefix_
  have at_ z (hz : z∈J.points) : Tangent.At s.heap (loc z) z := heap ▸ Tangent.fields st hz
  have me : x∈L := by simp [cut]
  have pair : Pair s loc x y := ⟨pos.nil_,by simpa [tip,Publish.encode] using pos.cand,
    pos.cursor,at_ x (spine.members _ me),at_ y (upperVertices_subset _ (mem_upperChain.mp mem))⟩
  obtain ⟨u,ev,frame,right,cand,flag⟩ := trial_exec pair pos.base (fun z hz => at_ _ (base z hz))
    (heap ▸ spine) (P:=P) ⟨tail,by simpa using cut⟩ pos.first (fun z hz => at_ _ (spine.members z hz))
  exact ⟨u,ev,frame,⟨(frame.preserved 0 (by decide)).trans pos.nil_,
    (frame.preserved 4 (by decide)).trans pair.left,right.trans pos.cursor,
    frame.heap ▸ pair.a,frame.heap ▸ pair.b⟩,cand,flag⟩

theorem Entry.discard (pos : Entry s loc L edge (P++[x]) y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (base : ∀z∈edge,z∈J.points) (mem : y∈J.visible) (spine : PacketSpine w.heap J d loc L)
    (prefix_ : ∃tail,L=(P++[x])++tail) (bad : ¬Good edge P.getLast? x y) :
    ∃t,(body d).Runs s t (bodyCost d) s.size ∧ Held s t ∧ Entry t loc L edge P y := by
  obtain ⟨u,ev,frame,arg,cand,flag⟩ := pos.trial st heap base mem spine prefix_
  have branch : (Comparison.equal 2 0).target u=some false := by simp [Comparison.target,arg.nil_,flag,bad]
  obtain ⟨t,go,f,right,last,ready⟩ := retreat_exec arg.nil_ arg.right ((held frame).base.trans pos.base) cand
  have act := Routine.branch_runs (P:=inspectPrev) (Q:=retreat.code 0) branch (retreat.sound 0 go).1
  rw [frame.size] at act
  have fix := (held frame).trans f
  refine ⟨t,(Routine.seq_runs 0 ((March.trial d).sound 0 ev).1 act).mono ?_ (by simp),
    fix,fix.nil_.trans pos.nil_,fix.base.trans pos.base,fix.first.trans pos.first,
    right.trans arg.right,last,ready⟩
  unfold bodyCost
  have le : retreat.cost≤ inspectCost := by decide +kernel
  omega

theorem Entry.check (pos : Entry s loc L edge (P++[x]) y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (base : ∀z∈edge,z∈J.points) (mem : y∈J.visible) (spine : PacketSpine w.heap J d loc L)
    (prefix_ : ∃tail,L=(P++[x])++tail) (good : Good edge P.getLast? x y)
    (prev : Selected J y prior) :
    ∃t,(body d).Runs s t (bodyCost d) s.size ∧ Held s t ∧
      t.reg 4=.ptr (loc x) ∧ (t.reg 2=.nil ↔ Move x y prior) ∧
      (Move x y prior → t.reg 1=Publish.encode loc prior) := by
  obtain ⟨u,ev,frame,arg,_,flag⟩ := pos.trial st heap base mem spine prefix_
  have branch : (Comparison.equal 2 0).target u=some true := by simp [Comparison.target,arg.nil_,flag,good]
  obtain ⟨t,go,f,ready,cur⟩ := inspect_runs st (frame.heap.trans heap) arg mem prev
  have act := Routine.branch_runs (P:=inspectPrev) (Q:=retreat.code 0) branch go
  rw [frame.size] at act
  refine ⟨t,(Routine.seq_runs 0 ((March.trial d).sound 0 ev).1 act).mono ?_ (by simp),
    held (frame.trans f),(f.preserved 4 (by decide)).trans arg.left,ready,cur⟩
  unfold bodyCost
  omega

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
