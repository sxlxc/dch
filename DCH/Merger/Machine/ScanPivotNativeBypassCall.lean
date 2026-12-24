module

public import DCH.Merger.Machine.ScanPivotNativeBypassShort
import Mathlib.Tactic

/-! Guard the ordinary algorithm with the constant-time chord test. The alternative algorithm preserves the certificate on the low endpoint. -/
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

namespace Zig.Bypass
open March Memo Trim Region Glide Turn Phase
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def algorithm (d : Bool) : Routine 10 9 :=
  .seq 0 ((check d).code 0) (.branch (.equal 2 3) (Full.algorithm d) (short d))

inductive Receipt (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) :
    Mate → ℕ → List Point → Prop
  | standard {left right : List Point} {F : Mate} {j : ℕ} {skipped : List Point}
      (cut : I.visible=left++p::right) (open_ : ¬Chord I d p left right)
      (path : Full.Receipt I d p L f F j skipped) : Receipt I d p L f F j skipped
  | chord {left right : List Point} (cut : I.visible=left++p::right)
      (plan : Chord I d p left right) : Receipt I d p L f (kept f p L) 0 []

theorem receipt (ready : Ready a I dir l r A B es) (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    ∃F j skipped,Receipt I d p L f F j skipped := by
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  by_cases hit : Chord I d p left right
  · exact ⟨_,_,_,.chord cut hit⟩
  · obtain ⟨_,_,_,path⟩ := Full.receipt ready law legal away dis
    exact ⟨_,_,_,.standard cut hit path⟩

theorem Receipt.bound (path : Receipt I d p L f F j skipped) (ok : I.Legal)
    (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    j≤2*(I.side (!d)).length ∧ skipped.Nodup ∧ skipped⊆I.side (!d) ∧ ∀x∈skipped,x∉fresh_ := by
  cases path with
  | standard _ _ plan => exact plan.bound ok law legal away dis
  | chord => simp

theorem runs_with (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (path : Receipt I d p L f F j skipped) :
    ∃t es loc,(algorithm d).Runs s t (3392+387*L.length+401*(fresh_).length+150*j+350*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F := by
  have pass {u t : Local} {es loc} (heap : u.heap=s.heap)
      (out : Compact.Result D u t dir l r A B es I d p L start loc ∧ OutputOwned u t dir l r A B es) :
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
    obtain ⟨out,frame⟩ := out
    refine ⟨?_,?_⟩
    · have sz : u.size=s.size := by simp [Store.size,heap]
      exact ⟨sz ▸ out.size,out.stable,out.valid,out.output,by rw [←heap];exact out.resident,by rw [←heap];exact out.frame⟩
    · simpa [OutputOwned,heap] using frame
  have fee : (check d).cost≤218 := check_cost
  cases path with
  | standard cut open_ plan =>
    obtain ⟨m,ev,eq,keep,pkt,dir_,flag⟩ := check_exec initial arg root legal.present (was_exclusive away dis) cut
    rw [decide_eq_true open_] at flag
    obtain ⟨t,es,loc,go,ready,result,out,next,book⟩ :=
      Full.runs_with (eq ▸ initial) law (eq ▸ tab) (keep.trans arg) (dir_.trans root)
        (by rw [pkt,eq];exact packet) legal away dis private_ plan
    have age : m.size=s.size := by simp [Store.size,eq]
    rw [age] at go
    have act := Routine.branch_runs (Q:=short d) flag go
    have h := pass eq ⟨result,out⟩
    exact ⟨_,_,_,(Routine.seq_runs 0 ((check d).sound 0 ev).1 act).mono (by omega) (by omega),
      eq ▸ ready,h.1,h.2,next,book⟩
  | chord cut plan =>
    obtain ⟨m,ev,eq,keep,pkt,dir_,flag⟩ := check_exec initial arg root legal.present (was_exclusive away dis) cut
    rw [decide_eq_false (not_not.mpr plan)] at flag
    obtain ⟨t,es,loc,go,ready,result,out,next,book⟩ :=
      short_runs (eq ▸ initial) law (eq ▸ tab) (keep.trans arg) (dir_.trans root)
        (by rw [pkt,eq];exact packet) legal away dis private_ cut plan
    have age : m.size=s.size := by simp [Store.size,eq]
    rw [age] at go
    have act := Routine.branch_runs (P:=Full.algorithm d) flag go
    have h := pass eq ⟨result,out⟩
    exact ⟨_,_,_,(Routine.seq_runs 0 ((check d).sound 0 ev).1 act).mono (by omega) (by omega),
      eq ▸ ready,h.1,h.2,next,book⟩

theorem runs (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F j skipped t es loc,Receipt I d p L f F j skipped ∧
      (algorithm d).Runs s t (3392+387*L.length+401*(fresh_).length+150*j+350*skipped.length)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨_,_,old,_⟩ := initial.1.expose
  obtain ⟨_,_,_,path⟩ := receipt old law legal away dis
  obtain ⟨_,_,_,go⟩ := runs_with initial law tab arg root packet legal away dis private_ path
  exact ⟨_,_,_,_,_,_,path,go⟩





end Zig.Bypass

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
