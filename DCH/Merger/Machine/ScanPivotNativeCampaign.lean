module

public import DCH.Merger.Machine.ScanPivotNativeJournal
import Mathlib.Tactic

/-! A common physical directory and one machine code serve the whole history, including switches of the input side and reports crossing a mixed edge. Slot arguments may be old surviving slots or newly transferred rows. -/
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

namespace History

variable {before after : State} {e : Request} {t : Local}

theorem Invoked.valid (call : Invoked D h dir l r before e after s t i) :
    after.Valid D h dir l r := by
  unfold State.Valid
  rw [←call.output,call.update]
  exact call.changed.next

theorem Invoked.survives (call : Invoked D h dir l r before e after s t i)
    {q : Point} {j : ℕ} (visible : q∈before.input.visible)
    (slot : Published before.heap dir l r before.a before.b before.input before.loc q j) :
    Published after.heap dir l r after.a after.b after.input after.loc q j ∧ after.loc q=before.loc q := by
  rw [←call.output,call.update]
  have mem := upperVertices_subset _ (mem_upperChain.mp visible)
  exact ⟨call.changed.preserves _ mem _ (call.input ▸ slot),call.changed.stable _ mem⟩

def work : Inputs → List Request → ℕ
  | _,[] => 0
  | I,e::es => e.clock I+work (e.next I) es

def units : Inputs → List Request → ℕ
  | _,[] => 0
  | I,e::es => e.units I+units (e.next I) es

def volume : Inputs → List Request → ℕ
  | _,[] => 0
  | I,e::es => e.volume I+volume (e.next I) es

def final : Inputs → List Request → Inputs
  | I,[] => I
  | I,e::es => final (e.next I) es

def Legal (D : Physical.Directory) (h : Storage) : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => e.Legal D h I ∧ Legal D h (e.next I) es

inductive Executes (D : Physical.Directory) (h : Storage) (dir l r : ℕ) :
    State → List Request → State → ℕ → ℕ → Prop
  | nil {s : State} (valid : s.Valid D h dir l r) : Executes D h dir l r s [] s 0 s.heap.keys.card
  | cons {s u t : State} {e : Request} {es : List Request} {a b : Local} {i time peak : ℕ}
      (head : Invoked D h dir l r s e u a b i)
      (tail : Executes D h dir l r u es t time peak) :
      Executes D h dir l r s (e::es) t (e.clock s.input+time) (max (a.size+e.volume s.input) peak)

variable {jobs : List Request} {time peak : ℕ}

theorem Executes.bounds (run : Executes D h dir l r before jobs after time peak) :
    after.Valid D h dir l r ∧ after.input=final before.input jobs ∧
    time=work before.input jobs ∧ time≤446*units before.input jobs ∧
    peak≤before.heap.keys.card+volume before.input jobs ∧
    after.heap.keys.card+2*jobs.length=before.heap.keys.card+volume before.input jobs := by
  induction run with
  | nil ok => exact ⟨ok,rfl,rfl,le_rfl,by simp [volume],by simp [volume]⟩
  | @cons s u t e es a b i time peak head _ ih =>
    obtain ⟨valid,eq,paid,bound,cap,size⟩ := ih
    rw [head.update] at eq paid bound cap size
    have delta : u.heap.keys.card+2=s.heap.keys.card+e.volume s.input := by
      rw [←head.output,←head.input,Request.volume,←Nat.add_assoc]
      exact head.changed.size
    have init : a.size=s.heap.keys.card := by simp [Store.size,head.input]
    refine ⟨valid,eq,by rw [work,paid],?_,?_,?_⟩
    · rw [units,Request.units,Request.clock]
      omega
    · rw [volume];omega
    · rw [volume,List.length_cons];omega

/-- The caller chooses the slot at each API boundary. The theorem for an individual
call accepts every published address, including addresses from previous packets. -/
theorem sequence (start_ : before.Valid D h dir l r) (legal : Legal D h before.input jobs) :
    ∃after peak, Executes D h dir l r before jobs after (work before.input jobs) peak := by
  induction jobs generalizing before with
  | nil => exact ⟨before,_,.nil start_⟩
  | cons e es ih =>
    obtain ⟨legal,tail⟩ := legal
    obtain ⟨i,slot⟩ := Session.slots start_ _ legal.edit.exposed
    let s : Local := ⟨fun j => if j=0 then .ptr i else if j=1 then e.head else .nil,before.heap⟩
    obtain ⟨u,t,head⟩ := invoke (s:=s) start_ legal slot rfl rfl rfl
    obtain ⟨after,peak,run⟩ := ih head.valid (head.update ▸ tail)
    rw [head.update] at run
    exact ⟨after,_,.cons head run⟩

end History

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
