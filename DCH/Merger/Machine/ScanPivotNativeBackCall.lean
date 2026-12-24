module

public import DCH.Merger.Machine.ScanPivotNativeBackApproach
import Mathlib.Tactic

/-! Compose the backward contact pass and Stride. The same finite program handles both search directions and exposes their actual traversals. -/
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

namespace Zig.Back
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def prepass (d : Bool) : Routine 14 9 :=
  .seq 0 (((inspectRight d).code 0).bank 4)
    (.branch (.equal 2 3) (.skip 14 9) (whenSame d))

theorem Approach.runs (path : Approach I d right wallet mid_ j)
    (init : Stored D dir l r A B I loc s.heap) (valid : Relay.Valid I wallet)
    (tab : Table s.heap I loc f) (arg : s.reg 0=.ptr (loc p)) (cut : I.visible=left++p::right) :
    ∃t,(prepass d).Runs (Relay.enter s loc wallet) (Relay.enter t loc mid_) (276+180*j) s.size ∧
      t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ t.reg 9=s.reg 9 := by
  obtain ⟨b,ev,eq,keep,pkt,dir_,next_,flag⟩ := inspectRight_exec d init arg cut
  have age : b.size=s.size := by simp [Store.size,eq]
  have fee : (inspectRight d).cost≤28 := by cases d <;> decide
  have go := Routine.bank_runs _ (book loc wallet) ((inspectRight d).sound 0 ev).1
  have test : (Comparison.equal 2 3).target (Relay.enter b loc wallet)=some (decide (¬Same I d right)) := flag
  cases path with
  | pass no =>
    rw [decide_eq_true no] at test
    have act := Routine.branch_runs (Q:=whenSame d) test (Routine.skip_runs (Relay.enter b loc wallet))
    have size : (Relay.enter b loc wallet).size=b.size := rfl
    exact ⟨b,(Routine.seq_runs 0 go act).mono (by omega) (by simp [age,size]),eq,keep,pkt,dir_⟩
  | @inspect y M j pos high path =>
    rw [decide_eq_false (not_not.mpr (show Same I d right from ⟨_,pos,high⟩))] at test
    obtain ⟨reg,v⟩ := init.1.index
    have st : Staged ⟨reg,s.heap⟩ I dir l r A B loc I.visible :=
      ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
        v.privateHeaders,v.refs,fun _ _ => id⟩
    have next : b.reg 4=.ptr (loc y) := by rw [next_,show right.head?=some y from pos];rfl
    obtain ⟨c,run,same,a,b',root⟩ := path.runs st eq (eq ▸ tab) valid
      (advance_guard cut pos).1 (keep.trans arg) next
    have act := Routine.branch_runs (P:=.skip 14 9) test run
    have size : (Relay.enter b loc wallet).size=b.size := rfl
    exact ⟨c,(Routine.seq_runs 0 go act).mono (by omega) (by simp [age,size]),
      same.trans eq,a.trans keep,b'.trans pkt,root.trans dir_⟩

def algorithm (d : Bool) : Routine 14 9 := .seq 0 (prepass d) (Stride.algorithm d)

def Receipt (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) (wallet : Wallet)
    (F : Mate) (new_ : Wallet) (k j : ℕ) (skipped : List Point) :=
  ∃left right mid_,I.visible=left++p::right ∧ Approach I d right wallet mid_ k ∧
    Stride.Receipt I d p L f mid_ F new_ j skipped

variable {k : ℕ}

theorem runs (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F new_ k j skipped t es loc,Receipt I d p L f wallet F new_ k j skipped ∧
      (algorithm d).Runs (Relay.enter s start wallet) (Relay.enter t loc new_)
        (3046+357*L.length+371*(fresh_).length+180*k+150*j+320*skipped.length)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨_,_,ready,_⟩ := initial.1.expose
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨M,k,step⟩ := choose (d:=d) valid ready.legal (was_exclusive away dis) cut
  have mid := step.valid valid ready.legal cut
  obtain ⟨b,first,heap,h,pkt,dir_⟩ := step.runs initial valid tab arg cut
  obtain ⟨F,w,j,skip,t,es,loc,path,body,at_,out,frame,done_⟩ := Stride.runs
    (s:=b) (heap ▸ initial) mid law (heap ▸ tab) (h.trans arg) (dir_.trans root)
    (by rw [pkt,heap];exact packet) legal away dis private_
  have size : b.size=s.size := by simp [Store.size,heap]
  rw [size] at body
  refine ⟨F,w,k,j,skip,t,es,loc,⟨_,_,_,cut,step,path⟩,
    (Routine.seq_runs 0 first body).mono (by omega) (by omega),heap ▸ at_,
    ⟨size ▸ out.size,out.stable,out.valid,out.output,?_,?_⟩,?_,done_⟩
  · rw [←heap];exact out.resident
  · rw [←heap];exact out.frame
  · simpa [OutputOwned,heap] using frame

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
