module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteActual
import Mathlib.Tactic

/-! Two nil tests choose the terminal routine. The first reads the published successor and the second checks the packet. -/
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

open Handoff

def gate : Small := .seq (load 0 6 4)
  (.seq (assign (.clear 2)) (.branch (.equal 1 2) .skip (assign (.copy 1 4))))

theorem gate_exec (init : Stored D dir l r A B I loc s.heap)
    (arg : s.reg 0=.ptr (loc p)) (cut : I.visible=left++p::right)
    (packet : Packet D s.heap L (s.reg 1)) :
    ∃t,gate.exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧
      t.reg 9=s.reg 9 ∧ (Comparison.equal 4 2).target t=some (decide (Top I p L)) := by
  have link := init.1.neighbors
  rw [cut,List.map_append,List.map_cons] at link
  have next_ : FingerTree.Code.read s.heap (loc p) 6=some (Publish.encode loc right.head?) := by
    simpa [name,Publish.encode,Option.map_map,Function.comp_def] using link.guards.2
  let a := s.put 4 (Publish.encode loc right.head?)
  let b := a.put 2 .nil
  have read : (load 0 6 4).exec s=some a := load_exec arg next_
  have clear : (assign (.clear 2) : Small).exec a=some b := rfl
  have empty_ : s.reg 1=.nil ↔ L=[] := by
    obtain ⟨ys,hi,_,pt,_⟩ := packet.contents
    cases ys <;> simp [hi,←pt,head]
  have cmp : (Comparison.equal 1 2).target b=some (decide (L=[])) := by
    simp [Comparison.target,b,a,Store.put,empty_]
  have eq : Top I p L ↔ L=[] ∧ right=[] := by
    constructor
    · rintro ⟨e,_,other⟩
      exact ⟨e,(same_position cut other).2⟩
    · rintro ⟨e,rfl⟩;exact ⟨e,_,cut⟩
  by_cases nil_ : L=[]
  · refine ⟨b,by simp [gate,Script.exec,read,clear,cmp,nil_],rfl,rfl,rfl,rfl,?_⟩
    subst L
    cases right <;> simp [Comparison.target,b,a,Store.put,Publish.encode,eq]
  · refine ⟨b.put 4 (b.reg 1),?_,rfl,rfl,rfl,rfl,?_⟩
    · simp only [gate,Script.exec,read,Option.bind_some,clear,cmp,decide_eq_false nil_,
        Bool.false_eq_true,↓reduceIte];rfl
    · simp [Comparison.target,b,a,Store.put,empty_,eq,nil_]

def terminal (d : Bool) : Routine 16 9 :=
  .seq 0 ((wipe.code 0).bank 2) (((edit d).bank 4).bank 2)

def merger (d : Bool) : Routine 16 9 := .seq 0 (((gate.code 0).bank 4).bank 2)
  (.branch (.equal 4 2) (terminal d) (Rebound.merger d))

def Receipt (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) (wallet : Wallet)
    (F : Mate) (new_ : Wallet) (k j : ℕ) (skipped : List Point) :=
  (Top I p L ∧ F=spliced f p L ∧ new_=empty ∧ k=0 ∧ j=0 ∧ skipped=[]) ∨
    (¬Top I p L ∧ Handoff.Receipt I d p L f wallet F new_ k j skipped)

end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
