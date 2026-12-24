module

public import DCH.Merger.Machine.ReplaceTurnPacking

/-! A source walk reaches all public and private rows. The handle and room addresses are taken from the old heap at the visited source cell. -/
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

structure Paths (u : Layout) (I : Inputs) (h : Storage) : Prop where
  primary : u.Primary I h
  next : ∀q∈u.coords,read h (u.locateAt q) 7=some (.ptr (u.room q true))
  last : ∀q∈u.coords,read h (u.room q true) 3=some (.ptr (u.room q false))

namespace Paths
local notation "rows" => TimeM.ret (logRows u h)

def roomWrite (u : Layout) (q : Point) (g : Bool) : Write :=
  (u.room q g,if g then blank (u.room q false) else fun _ => .nil)

theorem eq (v : Paths u I h) (m : c∈u.A++u.B) :
    cargo h c=[copy h c.addr,copy h c.base,copy h (u.locateAt c.point),
      roomWrite u c.point true,roomWrite u c.point false] := by
  have f : read h c.addr 2=some (.ptr (u.locateAt c.point)) := by
    rcases List.mem_append.mp m with m|m
    · exact v.primary.backlink (d:=false) m
    · exact v.primary.backlink (d:=true) m
  have z : c.point∈u.coords := List.mem_map_of_mem m
  rw [cargo,Layout.pointer_of f,Layout.pointer_of (v.next _ z),Layout.pointer_of (v.last _ z)]
  rfl

theorem row (v : Paths u I h) (m : c∈u.A++u.B) :
    copy h c.addr∈rows ∧ copy h c.base∈rows ∧ copy h (u.locateAt c.point)∈rows ∧
      ∀g,roomWrite u c.point g∈rows := by
  rw [log_eq]
  have all_ (y : Write) (my : y∈cargo h c) :
      y∈header u h++(u.A++u.B).flatMap (cargo h) :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,m,my⟩)
  refine ⟨all_ _ ?_,all_ _ ?_,all_ _ ?_,?_⟩
  · rw [v.eq m];simp
  · rw [v.eq m];simp
  · rw [v.eq m];simp
  · intro g
    apply all_
    rw [v.eq m]
    cases g <;> simp

theorem held (v : Paths u I h) (m : i∈u.owned) : copy h i∈rows := by
  simp only [Layout.owned,footprint,List.mem_cons,List.mem_append,List.mem_map] at m
  rcases m with rfl|rfl|rfl|((⟨c,m,rfl⟩|⟨c,m,rfl⟩)|⟨e,m,rfl⟩)
  · rw [log_eq];exact List.mem_append_left _ List.mem_cons_self
  · rw [log_eq];exact List.mem_append_left _ (.tail _ List.mem_cons_self)
  · rw [log_eq];exact List.mem_append_left _ (.tail _ (.tail _ List.mem_cons_self))
  · exact (v.row (List.mem_append.mpr m)).1
  · exact (v.row (List.mem_append.mpr m)).2.1
  · obtain ⟨_,tab⟩ := v.primary.ready
    rw [←locate_mem tab.points m]
    exact (v.row (tab.primary_in m)).2.2.1

theorem rooms (v : Paths u I h) (m : q∈u.coords) (g : Bool) :
    roomWrite u q g∈rows := by
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  exact (v.row mc).2.2.2 g

theorem entries (v : Paths u I h) (z : Write) (m : z∈rows) :
    (∃i∈u.owned,z=copy h i) ∨ ∃q∈u.coords,∃g,z=roomWrite u q g := by
  rw [log_eq] at m
  rcases List.mem_append.mp m with head|body
  · simp only [header,List.mem_cons,List.not_mem_nil,or_false] at head
    rcases head with rfl|rfl|rfl
    · exact .inl ⟨_,List.mem_cons_self,rfl⟩
    · exact .inl ⟨_,.tail _ List.mem_cons_self,rfl⟩
    · exact .inl ⟨_,.tail _ (.tail _ List.mem_cons_self),rfl⟩
  obtain ⟨c,mc,m⟩ := List.mem_flatMap.mp body
  have zc : c.point∈u.coords := List.mem_map_of_mem mc
  rw [v.eq mc] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl
  · exact .inl ⟨_,.tail _ (.tail _ (.tail _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map_of_mem mc))))),rfl⟩
  · exact .inl ⟨_,.tail _ (.tail _ (.tail _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map_of_mem mc))))),rfl⟩
  · exact .inl ⟨_,(v.primary.position zc).1,rfl⟩
  · exact .inr ⟨_,zc,true,rfl⟩
  · exact .inr ⟨_,zc,false,rfl⟩

end Paths

end Switch

end DCH.Merger.Physical.PaperReplace
