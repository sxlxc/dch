module

public import DCH.Merger.Machine.ScanPivotNativeLevel
import Mathlib.Tactic

/-! Start on the public shell. Its handle records both the private merger and the occupied side, so this dispatch needs no external map of locators. -/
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

theorem Result_transport {es' : List Item} {s' t : Local}
    (a : Ready m I dir l r A B es) (b : Ready n I dir l r A B es')
    (heaps : m.heap=n.heap) (same : s.heap=s'.heap)
    (out : Result D s t dir l r A B es I d p L start loc) :
    Result D s' t dir l r A B es' I d p L start loc := by
  have sz : s.size=s'.size := by simp [Store.size,same]
  refine ⟨sz ▸ out.size,out.stable,out.valid,out.output,by rw [←same];exact out.resident,?_⟩
  intro i live free
  rw [←same] at live ⊢
  apply out.frame _ live
  intro member
  apply free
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

def openSlot : Small := .seq (load 0 3 0)
  (.seq (load 0 8 9) (.seq (load 0 3 2) (assign (.clear 3))))

def dispatch (code : Bool → Routine 10 9) : Routine 10 9 :=
  .seq 0 (openSlot.code 0) (.branch (.equal 2 3) (code true) (code false))

theorem openSlot_exec (ready : Ready m I dir l r A B es)
    (eq : s.heap=m.heap)
    (slot : s.reg 0=.ptr i)
    (entry : FingerTree.Code.read s.heap i 3=some (.ptr (locate es p)))
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) :
    ∃u,openSlot.exec s=some u ∧ u.heap=s.heap ∧ u.reg 0=.ptr (locate es p) ∧
      u.reg 1=s.reg 1 ∧ u.reg 9=.ptr dir ∧ (Comparison.equal 2 3).target u=some d := by
  have hit := points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed))
  have parent := (ready.indexed.refs _ hit).2.2.1
  obtain ⟨tag,rd,branch⟩ := ready_members ready p legal.exposed false
  rw [←eq] at parent rd
  let a := s.put 0 (.ptr (locate es p))
  let b := a.put 9 (.ptr dir)
  let c := b.put 2 tag
  have atA : a.reg 0=.ptr (locate es p) := by simp [a,Store.put]
  have atB : b.reg 0=.ptr (locate es p) := by simp [b,Store.put,atA]
  have first : (load 0 3 0).exec s=some a := load_exec slot entry
  have second : (load 0 8 9).exec a=some b := load_exec atA parent
  have third : (load 0 3 2).exec b=some c := load_exec atB rd
  refine ⟨c.put 3 .nil,?_,rfl,atB,rfl,?_,?_⟩
  · simp [openSlot,Script.exec,first,second,third,assign,Atom.exec,Assignment.eval]
  · simp [c,b,Store.put]
  · cases d
    · have diff := branch.mpr legal.present
      simp [c,Comparison.target,Store.put,diff]
    · have nil_ : tag=.nil := not_not.mp (fun ne => away (branch.mp ne))
      simp [c,Comparison.target,Store.put,nil_]

end Init

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
