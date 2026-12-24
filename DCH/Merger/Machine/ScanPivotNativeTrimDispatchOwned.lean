module

public import DCH.Merger.Machine.ScanPivotNativeTrimChooseOwned
import Mathlib.Tactic

/-! Transport ownership from the input's abstract locator table to the actual rows used for slot dispatch. -/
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

namespace Init

theorem Owned_transport {es' : List Item} {s' t : Local}
    (a : Ready m I dir l r A B es) (b : Ready n I dir l r A B es')
    (heaps : m.heap=n.heap) (same : s.heap=s'.heap)
    (out : OutputOwned s t dir l r A B es) : OutputOwned s' t dir l r A B es' := by
  intro cells hd ch i hi
  rw [←same]
  apply (out cells hd ch i hi).imp_right
  intro member

  rcases List.mem_append.mp member with src|handle
  · exact List.mem_append_left _ src
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp handle
  obtain ⟨⟨_,valid⟩,back,_⟩ := a.refs e he
  obtain ⟨g,v,own,_⟩ := valid.owned
  have hv : v∈if g then B else A := by rw [←a.side];exact List.mem_filterMap.mpr ⟨e,he,own⟩
  obtain ⟨f,hf,other,_⟩ := b.members hv
  have val := back g v own
  rw [heaps] at val
  exact List.mem_append_right _ (List.mem_map.mpr ⟨f,hf,
    Word.ptr.inj (Option.some.inj (((b.refs f hf).2.1 g v other).symm.trans val))⟩)

theorem dispatch_runs_owned {code : Bool → Routine 10 9} {cost : ℕ}
    (initial : Stored D dir l r A B I start s.heap)
    (ready : Ready m I dir l r A B es) (eq : s.heap=m.heap)
    (slot : s.reg 0=.ptr i)
    (entry : FingerTree.Code.read s.heap i 3=some (.ptr (locate es p)))
    (align_ : locate es p=start p)
    (packet : Packet D s.heap L (s.reg 1))
    (legal : LegalReplace I d p L) (away : p∉I.side (!d))
    (run : ∀u : Local,Stored D dir l r A B I start u.heap →
      u.reg 0=.ptr (start p) → u.reg 9=.ptr dir → Packet D u.heap L (u.reg 1) →
      ∃t es' loc,(code d).Runs u t cost (u.size+2*L.length+(fresh_).length) ∧
        (∃reg,Ready ⟨reg,u.heap⟩ I dir l r A B es') ∧
        Result D u t dir l r A B es' I d p L start loc ∧ OutputOwned u t dir l r A B es') :
    ∃t loc,(dispatch code).Runs s t (cost+9)
      (s.size+2*L.length+(fresh_).length) ∧
      Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es := by
  obtain ⟨u,open_,heap,handle,pkt,root,test⟩ := openSlot_exec ready eq slot entry legal away
  obtain ⟨t,es',loc,body,⟨reg,b⟩,out,issued⟩ :=
    run u (heap ▸ initial) (align_ ▸ handle) root (by rw [pkt,heap];exact packet)
  have act := Routine.branch_runs (P:=code true) (Q:=code false) test
    (show (if d then code true else code false).Runs u t cost (u.size+2*L.length+(fresh_).length) by
      rw [show (if d then code true else code false)=code d by cases d <;> rfl]
      exact body)
  have size : u.size=s.size := by simp [Store.size,heap]
  rw [size] at act
  refine ⟨t,loc,(Routine.seq_runs 0 (openSlot.sound 0 open_).1 act).mono ?_ (by omega),
    Result_transport b ready (heap.trans eq) heap out,Owned_transport b ready (heap.trans eq) heap issued⟩
  rw [show openSlot.cost=7 by decide]
  omega


end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
