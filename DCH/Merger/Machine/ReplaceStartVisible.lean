module

public import DCH.Merger.Machine.ReplaceStartInstall
public import DCH.Merger.Machine.ReplaceStartAtlas

/-! Read the shell addresses from the public packet before its list
cells are released. The resulting cursor uses the very same cells as
the two source lists. No search by coordinate is needed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean
open scoped Classical



namespace Startup
namespace Source
variable {I : Inputs} {h : Storage} {A B : List Cell} {loc : Point→ℕ}
    {room : Point → Bool → ℕ} {ids : List ℕ} {out : Mem}

open Reclaim (Keeps)
namespace Layout
variable {u : Layout} {k : Storage} {j : ℕ} {q : Point}

open Matching

variable {d : Bool} {c : Cell}

theorem Primary.backlink (p : u.Primary I h) (m : c∈u.source d) :
    read h c.addr 2=some (.ptr (u.locateAt c.point)) := by
  obtain ⟨_,t⟩ := p.ready
  obtain ⟨e,me,oc,_,eq⟩ := t.members (d:=d) m
  rw [locateAt,eq]
  exact (t.refs e me).2.1 d c oc

def shell (h : Storage) (i : ℕ) : Option Cell := do
  let some (.ptr a) := read h i 0 | none
  let some (.scalar x) := read h a 0 | none
  let some (.scalar y) := read h a 1 | none
  pure ⟨i,a,(x,y)⟩

def follow (h : Storage) (j : ℕ) : Option Cell :=
  match read h j 3 with
  | some (.ptr i) => shell h i
  | _ =>
    match read h j 4 with
    | some (.ptr i) => shell h i
    | _ => none

theorem shell_eq (a : read h c.addr 0=some (.ptr c.base)) (b : Physical.Base h c) :
    shell h c.addr=some c := by
  obtain ⟨row,hit,x,y⟩ := b
  have l : read h c.base 0=some (.scalar c.point.1) := by simp [FingerTree.Code.read,hit,x]
  have r : read h c.base 1=some (.scalar c.point.2) := by simp [FingerTree.Code.read,hit,y]
  simp [shell,a,l,r]

theorem Primary.follow (p : u.Primary I h) (m : q∈u.coords) :
    ∃c,Layout.follow h (u.locateAt q)=some c ∧ c.point=q ∧ (c∈u.A ∨ c∈u.B) := by
  obtain ⟨_,t⟩ := p.ready
  obtain ⟨e,me,eq,addr⟩ := t.item m
  obtain ⟨b,val⟩ := (t.refs e me).1
  have pick (d : Bool) (c : Cell) (owns : e.group.owners.atSide d=some c) :
      shell h c.addr=some c ∧ c.point=q ∧ (c∈u.A ∨ c∈u.B) := by
    obtain ⟨pt,a,bas⟩ := val.rows d c owns
    have member : c∈u.es.filterMap (fun e => e.group.owners.atSide d) := List.mem_filterMap.mpr ⟨e,me,owns⟩
    rw [t.side d] at member
    exact ⟨shell_eq a bas,pt.trans eq,by cases d; exact .inl member; exact .inr member⟩
  have a : read h e.addr 3=some (ptr ((e.group.owners.atSide false).map Cell.addr)) := val.shell false
  have b' : read h e.addr 4=some (ptr ((e.group.owners.atSide true).map Cell.addr)) := val.shell true
  rw [locateAt,←addr]
  cases L : e.group.owners.atSide false with
  | some c =>
    obtain ⟨got,rest⟩ := pick false c L
    rw [L] at a
    exact ⟨c,by rw [Layout.follow,a]; exact got,rest⟩
  | none =>
    rw [L] at a
    obtain ⟨d,c,owned,_⟩ := val.owned
    cases d
    · rw [L] at owned
      cases owned
    · obtain ⟨got,rest⟩ := pick true c owned
      rw [owned] at b'
      exact ⟨c,by rw [Layout.follow,a,b'];exact got,rest⟩

/-- Packet read and advance, two conditional loads, dereference and
two scalar loads, one allocation and five field writes. -/
def showCells (h : Storage) : List ℕ → TimeM ℕ (List Cell)
  | [] => do TimeM.tick 1; pure []
  | i::is => do
    TimeM.tick 16
    let cs ← showCells h is
    pure ((follow h i).toList ++ cs)

theorem show_time (h : Storage) (ids : List ℕ) : (showCells h ids).time=16*ids.length+1 := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    rw [showCells]
    simp only [TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,List.length_cons,ih]
    omega

theorem Primary.show_rows (p : u.Primary I h) (ok : I.Legal)
    (ids_ : ids=I.visible.map u.locateAt) :
    Shared I ⟨u.A,u.B,(showCells h ids).ret⟩ := by
  have read_all (ps : List Point) (included : ∀x∈ps,x∈u.coords) :
      let cs := (showCells h (ps.map u.locateAt)).ret
      cs.map Cell.point=ps ∧ ∀c∈cs,c∈u.A ∨ c∈u.B := by
    induction ps with
    | nil => exact ⟨rfl,fun _ x => by cases x⟩
    | cons x ps ih =>
      obtain ⟨c,hit,coord,owns⟩ := p.follow (included x List.mem_cons_self)
      obtain ⟨same,sub⟩ := ih (fun _ m => included _ (.tail _ m))
      rw [List.map_cons,showCells]
      simp only [TimeM.ret_bind,TimeM.ret_pure,hit,Option.toList_some,List.cons_append,List.nil_append]
      refine ⟨congrArg₂ List.cons coord same,?_⟩
      intro v m
      rcases List.mem_cons.mp m with rfl|m
      · exact owns
      · exact sub v m
  subst ids
  obtain ⟨same,sub⟩ := read_all I.visible (fun _ m => p.visible m)
  exact ⟨⟨(p.points false).trans ok.1,(p.points true).trans ok.2,same⟩,sub⟩

end Layout

end Source

end Startup

end DCH.Merger.Physical.PaperReplace
