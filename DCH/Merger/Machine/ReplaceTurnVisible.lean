module

public import DCH.Merger.Machine.ReplaceTurnHead

/-! Recover the public locator packet in order. The traversal consumes next pointers up to null and charges one list cell per visible handle. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean ClipAccess
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)

namespace Switch
variable {h : Storage} {root : ℕ} {xs : List Cell} {u w : Cell}

open Startup Startup.Source
open Reclaim (Keeps)
variable {u : Layout} {q : Point} {c : Cell} {i j : ℕ}
local notation "N" => I.left.length+I.right.length

def beginAt (u : Layout) (h : Storage) : TimeM ℕ (Option ℕ) := do
  let a ← heads h u.A
  let b ← heads h u.B
  TimeM.tick 4
  pure (a.head?.or b.head?)

theorem start (b : u.Primary I h) :
    (beginAt u h).ret=(I.visible.map u.locateAt).head? ∧
      (beginAt u h).time=18*(N)+6 := by
  obtain ⟨_,t⟩ := b.ready
  have len : u.A.length+u.B.length=N := by
    simpa only [List.length_map] using congrArg₂ (fun x y : ℕ => x+y) (congrArg List.length t.left)
      (congrArg List.length t.right)
  simp only [beginAt,TimeM.time_bind,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_pure,TimeM.time_tick,
    (head_list _ _).1,(head_list _ _).2]
  refine ⟨?_,by omega⟩
  rw [←List.head?_append,←List.filterMap_append]
  have sound : ∀j∈(u.A++u.B).filterMap (probe h),(I.visible.map u.locateAt).head?=some j := by
    intro j mj
    obtain ⟨v,m,eq⟩ := List.mem_filterMap.mp mj
    obtain ⟨rfl,here,read_⟩ := (probe_at b m).mp eq
    exact before_first b.shown (List.mem_map_of_mem here) read_
  have complete : ∀j,(I.visible.map u.locateAt).head?=some j →
      j∈(u.A++u.B).filterMap (probe h) := by
    intro j hit
    obtain ⟨p,vis,rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? hit)
    obtain ⟨v,m,rfl⟩ := List.mem_map.mp (b.visible vis)
    exact List.mem_filterMap.mpr ⟨v,m,(probe_at b m).mpr ⟨rfl,vis,head_read b.shown hit⟩⟩
  cases e : (u.A++u.B).filterMap (probe h) with
  | nil =>
    cases z : (I.visible.map u.locateAt).head? with
    | none => rfl
    | some j =>
      have impossible := complete j z
      rw [e] at impossible
      cases impossible
  | cons j js =>
    rw [e] at sound
    exact (sound j List.mem_cons_self).symm

inductive Follow (h : Storage) : Option ℕ → List ℕ → ℕ → Prop
  | nil : Follow h none [] 1
  | step (i : ℕ) {next : Option ℕ} {ids : List ℕ} {time : ℕ}
      (seen : read h i 6=some (BridgeCode.name next))
      (rest : Follow h next ids time) : Follow h (some i) (i::ids) (8+time)

theorem followed (ids : List ℕ) (links : Links h 6 ids .nil) :
    Follow h ids.head? ids (8*ids.length+1) := by
  induction ids with
  | nil => exact .nil
  | cons i ids ih =>
    have seen : read h i 6=some (BridgeCode.name ids.head?) := by
      have e := links.1
      cases ids <;> exact e
    rw [List.length_cons,show 8*(ids.length+1)+1=8+(8*ids.length+1) by omega]
    exact .step _ seen (ih links.2)

def Packet (u : Layout) (h : Storage) (ids : List ℕ) (n : ℕ) :=
  ∃t,Follow h (beginAt u h).ret ids t ∧ n=(beginAt u h).time+t

theorem packet (b : u.Primary I h) :
    ∃n,Packet u h (I.visible.map u.locateAt) n ∧ n≤26*(N)+7 := by
  obtain ⟨x,y⟩ := start b
  have ok := followed _ b.shown.forward
  rw [←x] at ok
  refine ⟨_,⟨_,ok,rfl⟩,?_⟩
  rw [y,List.length_map]
  have := visible_length I
  omega

end Switch

end DCH.Merger.Physical.PaperReplace
