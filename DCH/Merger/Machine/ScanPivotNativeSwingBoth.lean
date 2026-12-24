module

public import DCH.Merger.Machine.ScanPivotNativeSwingCall
import Mathlib.Tactic

/-! Transfer the disappearing guard first, then search from both ends of the affected window on the same machine. -/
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

namespace Zig.Swing
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

namespace Both

def algorithm (d : Bool) : Routine 10 9 := .seq 0 (Glide.prepass d) (Swing.algorithm d)

def Receipt (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f F : Mate)
    (j : ℕ) (skipped : List Point) :=
  ∃left right M j₁ j₂,I.visible=left++p::right ∧ Glide.Move I d p right f M j₁ ∧
    Swing.Receipt I d p L M F j₂ skipped ∧ j=j₁+j₂

theorem receipt (ready : Ready a I dir l r A B es) (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    ∃F j skipped,Receipt I d p L f F j skipped := by
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  have old := Glide.was_exclusive away dis
  obtain ⟨_,_,move⟩ := Glide.choose_move law legal.present old cut
  have mid := (move.sweep law ready.legal legal.present old cut).1
  obtain ⟨_,_,_,walk⟩ := Swing.receipt ready mid legal away dis
  exact ⟨_,_,_,_,_,_,_,_,cut,move,walk,rfl⟩

theorem runs_with (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (path : Receipt I d p L f F j skipped) :
    ∃t es loc,(algorithm d).Runs s t (2592+357*L.length+371*(fresh_).length+150*j+320*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨reg,es,ready,agree⟩ := initial.1.expose
  obtain ⟨left,right,M,j₁,j₂,cut,move,plan,rfl⟩ := path
  have old := Glide.was_exclusive away dis
  obtain ⟨b,go,refs⟩ := move.runs initial law tab arg root legal.present old cut
  have mid := (move.sweep law ready.legal legal.present old cut).1
  have writes := refs.frame
  have house := writes.stored initial
  obtain ⟨g,es',other,align_⟩ := house.1.expose
  obtain ⟨t,es'',loc,run,⟨h',src⟩,res,out,new_,fields⟩ := Swing.runs_with house mid refs.table
    (refs.pivot_.trans arg) (refs.root.trans root) (by rw [refs.packet];exact writes.packet packet)
    legal away dis private_ plan
  have result := Init.Result_transport src other rfl (s':=b) rfl res
  have output := Init.Owned_transport src other rfl (s':=b) rfl out
  have size : b.size=s.size := congrArg Finset.card writes.size
  rw [size] at run
  have transfer {i : ℕ} (ne : i∉owned dir l r A B es) :=
    private_rows ready agree other align_ ne
  refine ⟨t,es,loc,(Routine.seq_runs 0 go run).mono (by omega) (by omega),
    ⟨reg,ready⟩,⟨size ▸ result.size,result.stable,result.valid,result.output,?_,?_⟩,?_,new_,fields⟩
  · obtain ⟨C,E,after,pkt,change⟩ := result.resident
    refine ⟨C,E,after,pkt,?_⟩
    unfold PrivateChange at change ⊢
    rw [writes.size] at change
    exact change
  · intro i hi ne
    exact (result.frame _ (writes.size ▸ hi) (transfer ne)).trans (writes.before ready agree ne)
  · intro cells hd ch i hi
    simpa [writes.size] using (output cells hd ch i hi).imp_right (not_imp_not.mp transfer)

theorem runs (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F j skipped t es loc,Receipt I d p L f F j skipped ∧
      (algorithm d).Runs s t (2592+357*L.length+371*(fresh_).length+150*j+320*skipped.length)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨_,_,old,_⟩ := initial.1.expose
  obtain ⟨_,_,_,path⟩ := receipt old law legal away dis
  obtain ⟨_,_,_,go⟩ := runs_with initial law tab arg root packet legal away dis private_ path
  exact ⟨_,_,_,_,_,_,path,go⟩


end Both

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
