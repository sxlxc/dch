module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteVolume
import Mathlib.Tactic

/-! Deleting the exposed maximum of either input. The same routine allows any interleaving and keeps its marks available for later edits. -/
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

open Boundary History
open Rebound (potential)
variable {a₀ a₁ : Marks} {before after : History.State} {jobs : List Request} {time peak : ℕ}

theorem direct (e : Handoff.Extra) (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (high : Maximum I d p L) :
    ∃F new_ skipped t es loc e',Receipt I d p L f wallet F new_ 0 0 skipped ∧
      (merger d).Runs (Handoff.wide s start wallet e) (Handoff.wide t loc new_ e')
        (5676+551*(fresh_).length) (s.size+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨F,new_,k,j,skipped,t,es,loc,e',path,go,⟨reg,ready⟩,res,out,next_,law',fields⟩ :=
    runs e initial valid law tab arg root packet legal away dis
      (by rw [high.1];simp)
  obtain ⟨rfl,rfl,fee⟩ := high.free ready.legal legal away dis path
  rw [fee,show L.length=0 by simp [high.1]] at go
  exact ⟨F,new_,skipped,t,es,loc,e',path,by simpa using go,⟨reg,ready⟩,res,out,next_,law',fields⟩

def Maxima : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => Maximum I e.side e.point e.packet ∧ Maxima (e.next I) es

theorem paid (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped)
    (path : Maxima before.input jobs) :
    k=0 ∧ j=0 ∧ skipped=[] ∧ packetSize jobs=0 ∧
      time=5685*jobs.length+551*volume before.input jobs := by
  induction run with
  | nil => simp [packetSize,volume]
  | @cons s u t e es a b i time peak b₁ b₂ a₁ a₂ xs ys f M F c w z head _ ih =>
    obtain ⟨high,rest⟩ := path
    obtain ⟨_,_,ready,_⟩ := head.old.ordinary.resident.1.expose
    obtain ⟨rfl,rfl,fee⟩ := high.free ready.legal head.eligible.edit head.eligible.away
      head.eligible.exclusive head.receipt
    obtain ⟨rfl,rfl,rfl,zero,tail⟩ := ih (head.update ▸ rest)
    have no : Rebound.charged s.input e xs=[] :=
      List.length_eq_zero_iff.mp ((Rebound.charged_length ..).trans fee)
    rw [no,clock,fee,packetSize,volume,←head.update,Request.volume,high.1]
    simp only [List.length_nil,List.length_cons,List.append_nil]
    exact ⟨trivial,trivial,trivial,by omega,by omega⟩

theorem admissible (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped)
    (path : Maxima before.input jobs) (live : Boundary.Live a₀) :
    ∃a₁,Through a₀ before.input jobs a₁ ∧ Boundary.Live a₁ := by
  induction run generalizing a₀ with
  | nil => exact ⟨_,rfl,live⟩
  | cons head _ ih =>
    obtain ⟨high,rest⟩ := path
    obtain ⟨_,_,ready,_⟩ := head.old.ordinary.resident.1.expose
    obtain ⟨mid,open_,next⟩ := high.move ready.legal head.eligible.edit live
    obtain ⟨final_,loop,stable⟩ := ih (head.update ▸ rest) next
    exact ⟨_,⟨mid,open_,head.update ▸ loop⟩,stable⟩

theorem compose (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped)
    (path : Maxima before.input jobs) (live : Boundary.Live a₀) (held : Match wallet a₀) :
    ∃a₁,Through a₀ before.input jobs a₁ ∧ Boundary.Live a₁ ∧ Match new_ a₁ ∧
      time+potential after.input F new_ a₁≤potential before.input f wallet a₀+
        9205*units before.input jobs := by
  obtain ⟨a₁,steps,valid⟩ := admissible run path live
  exact ⟨a₁,steps,valid,mixed run held steps⟩

end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
