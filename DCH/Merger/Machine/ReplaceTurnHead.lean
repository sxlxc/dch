module

public import DCH.Merger.Machine.ReplaceTurnProjection

/-! Find the first visible locator by its membership mark and null predecessor during a source walk. This needs no permanent head register. -/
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

def probe (h : Storage) (c : Cell) : Option ℕ :=
  let a := Layout.pointer h c.addr 2
  if read h a 2=some (.ptr a) ∧ read h a 1=some .nil then some a else none

def heads (h : Storage) : List Cell → TimeM ℕ (List ℕ)
  | [] => do TimeM.tick 1; pure []
  | c::cs => do
    TimeM.tick 18
    let res ← heads h cs
    pure ((probe h c).toList++res)

theorem head_list (h : Storage) (xs : List Cell) :
    (heads h xs).ret=xs.filterMap (probe h) ∧ (heads h xs).time=18*xs.length+1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    simp only [heads,TimeM.time_bind,TimeM.ret_bind,TimeM.ret_pure,TimeM.time_pure,
      TimeM.time_tick,ih.1,ih.2,List.filterMap_cons,List.length_cons]
    refine ⟨?_,by omega⟩
    cases probe h c <;> rfl

variable {ids : List ℕ}

theorem before_first (links : Doubly h ids) (m : i∈ids) (first : read h i 1=some .nil) :
    ids.head?=some i := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp m
  have back := links.backward
  rw [List.reverse_append,List.reverse_cons,List.append_assoc,links_append] at back
  have next := back.2.1
  rw [first] at next
  cases a with
  | nil => rfl
  | cons x xs =>
    cases h : xs.reverse with
    | nil => simp [nextAt,h] at next
    | cons => simp [nextAt,h] at next

theorem head_read (links : Doubly h ids) (eq : ids.head?=some i) :
    read h i 1=some .nil := by
  cases ids with
  | nil => cases eq
  | cons a ids =>
    have back := links.backward
    rw [List.reverse_cons,links_append] at back
    cases eq
    exact back.2.1

theorem probe_at (b : u.Primary I h) (m : c∈u.A++u.B) :
    probe h c=some i ↔ i=u.locateAt c.point ∧ c.point∈I.visible ∧
      read h i 1=some .nil := by
  obtain ⟨_,t⟩ := b.ready
  obtain ⟨e,me,pt,addr⟩ := t.item (List.mem_map_of_mem m)
  have f : read h c.addr 2=some (.ptr (u.locateAt c.point)) := by
    rcases List.mem_append.mp m with a|a
    · exact b.backlink (d:=false) a
    · exact b.backlink (d:=true) a
  have mark := (t.refs e me).2.2.2
  rw [addr,pt] at mark
  rw [probe,Layout.pointer_of f]
  simp only [Layout.locateAt,mark,SharedHandle.Creation.markWord]
  by_cases v : c.point∈I.visible
  · by_cases r : read h (locate u.es c.point) 1=some .nil
    · simp only [v,r,↓reduceIte,and_self,Option.some.injEq,true_and]
      exact ⟨fun e => ⟨e.symm,e ▸ r⟩,fun g => g.1.symm⟩
    · simp only [v,r,↓reduceIte,true_and,reduceCtorEq]
      exact iff_of_false id (fun z => r (z.1 ▸ z.2))
  · simp [v]

end Switch

end DCH.Merger.Physical.PaperReplace
