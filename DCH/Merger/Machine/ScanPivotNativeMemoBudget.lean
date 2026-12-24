module

public import DCH.Merger.Machine.ScanPivotNativeMemoScreen
import Mathlib.Tactic

/-! A reserve for a fixed live right guard pays for exactly one cold traversal. On a sequence of screened edits, the reserve telescopes without a new charge for the sibling length. -/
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

variable {f F : Mate}

def reserve (I : Inputs) (f : Mate) (d : Bool) (y : Point) :=
  if Active f y then 0 else 320*(I.side (!d)).length

def Screened (I : Inputs) (d : Bool) (p y : Point) :=
  y∈I.side d ∧ ∃left right,I.visible=left++p::y::right ∧ Covered (I.side (!d)) left y

theorem unique_position {P Q U V : List Point} (hp : p∉P) (hu : p∉U)
    (e : P++p::Q=U++p::V) : P=U ∧ Q=V := by
  induction P generalizing U with
  | nil =>
    cases U with
    | nil => simpa using e
    | cons u us =>
      have id : p=u := (List.cons.inj e).1
      exact False.elim (hu (by simp [id]))
  | cons x xs ih =>
    cases U with
    | nil =>
      have id : x=p := (List.cons.inj e).1
      exact False.elim (hp (by simp [id]))
    | cons u us =>
      obtain ⟨rfl,tail⟩ := List.cons.inj e
      obtain ⟨a,b⟩ := ih (U:=us) (fun h => hp (List.mem_cons_of_mem _ h))
        (fun h => hu (List.mem_cons_of_mem _ h)) tail
      exact ⟨by rw [a],b⟩

theorem Receipt.paid (path : Receipt I d p L f F skipped)
    (ready : Ready a I dir l r A B es) (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (h : Screened I d p y) :
    320*skipped.length+reserve target_ F d y≤reserve I f d y := by
  have le := path.limit
  have same : (target_).side (!d)=I.side (!d) := Solo.other_after I d p L
  rcases path with ⟨_,rfl,rfl⟩|⟨gone,U,V,lo,hi,_,cut,plan⟩
  · simp [reserve,same]
  obtain ⟨own,left,right,before,cover⟩ := h
  have inc := upperChain_increasing I.points
  change List.Pairwise _ I.visible at inc
  have split {P Q : List Point} (eq : I.visible=P++p::Q) :
      p∉P ∧ ∀q∈Q,q≠p := by
    have ord := inc
    rw [eq] at ord
    obtain ⟨_,tail,order⟩ := List.pairwise_append.mp ord
    exact ⟨fun m => lt_irrefl _ (order _ m _ List.mem_cons_self),
      fun _ m e => ((List.pairwise_cons.mp tail).1 _ m).ne' (congrArg Prod.fst e)⟩
  obtain ⟨rfl,rfl⟩ := unique_position (split cut).1 (split before).1 (cut.symm.trans before)
  have stay := (split cut).2 _ List.mem_cons_self
  have mid := law.after ready.legal legal gone (absent ready legal gone away) dis
  obtain ⟨on,skip⟩ := plan.protected mid (keep_side own stay)
  by_cases used : Active f y
  · have warm := active_after ready.legal legal gone law dis away own stay used
    rw [skip (same ▸ cover) warm]
    simp [reserve,on]
  · simp [reserve,on,used,le]

theorem amortized (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (h : Screened I d p y) :
    ∃F skipped t es loc time,Receipt I d p L f F skipped ∧
      (algorithm d).Runs s t time (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧
      time+reserve target_ F d y≤reserve I f d y+1717*(1+L.length+(fresh_).length) := by
  obtain ⟨F,skipped,t,es,loc,receipt_,run,⟨reg,ready⟩,result,out,ok,fields⟩ :=
    runs initial law tab arg root packet legal away dis private_
  have budget := receipt_.paid ready law legal away dis h
  exact ⟨F,skipped,t,es,loc,_,receipt_,run,⟨reg,ready⟩,result,out,ok,fields,by omega⟩

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
