module

public import DCH.Hull.ChartSlotInsertPhysical
public import DCH.Hull.ChartSlotArgs
import Mathlib.Tactic

/-! Only six words persist between calls. The next call accepts an arbitrary caller frame and arbitrary scratch registers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}


/-- A port snapshot has the size of one chart record. -/
def handles (s : Host 24) : Extra :=
  ![s.reg 5,s.reg 10,s.reg 12,s.reg 13,s.reg 14,s.reg 25]

def vacant (level : Word) : Extra := ![level,.nil,.nil,.nil,.nil,.nil]

def Waiting (v : Tagged hs hp j) (d : JoinDelete.Physical.Directory)
    (db : Slot.Table (epochHeight j)) (ids : List ℕ)
    (a : Extra) (m w : Rows 6) (H : Rows 9) (mate : ℕ → ℕ) :=
  ∃s : Host 24,handles s=a ∧ Occupied v d db ids s m w ∅ H mate

variable {v : Tagged hs hp j} {s t : Host 24}

theorem reframe (ok : Occupied v d db ids s m w frame H mate)
    {other : Rows 6} (eq : t.heap=w ∪ other) (dis : w.Disjoint other)
    (same : handles t=handles s) (open_ : Opened H (t.reg ∘ reg)) :
    Occupied v d db ids t m w other H mate := by
  have keep (i : Fin 6) := congrFun same i
  refine ⟨⟨open_,eq,dis,?_,ok.start.data.heap,fun _ => rfl⟩,
    ⟨⟨(show t.reg 10=s.reg 10 from keep 1).trans ok.state.ready.root,?_,?_,
      ok.state.ready.rank,ok.state.ready.separated,?_⟩,ok.state.space⟩,ok.rank,ok.roots,ok.empty⟩
  · change Release w (t.reg 25)
    rw [show t.reg 25=s.reg 25 from keep 5];exact ok.start.data.release
  · change Header.Level (t.reg 5) j
    rw [show t.reg 5=s.reg 5 from keep 0];exact ok.state.ready.level
  · change Pool db m (t.reg 12) (t.reg 13) _
    rw [show t.reg 12=s.reg 12 from keep 2,show t.reg 13=s.reg 13 from keep 3]
    exact ok.state.ready.pool
  · change Release m (t.reg 14)
    rw [show t.reg 14=s.reg 14 from keep 4];exact ok.state.ready.release

theorem Occupied.waiting (ok : Occupied v d db ids s m w frame H mate) :
    Waiting v d db ids (handles s) m w H mate :=
  ⟨⟨s.reg,w ∪ ∅⟩,rfl,reframe ok rfl (Finmap.disjoint_empty _).symm rfl ok.start.ready⟩

theorem empty_waiting (hs : Merger.Spec op rep φ C) (hp : VerticalHeap V D) (j : ℕ)
    (d : JoinDelete.Physical.Directory) (x : Word) (level : Header.Level x j) :
    Waiting (Tagged.init hs hp j).ret d (Slot.Table.empty _) [] (vacant x) ∅ ∅ ∅ (fun _ => 0) := by
  let s : Host 24 := ⟨fun i => if i=5 then x else .nil,∅⟩
  have ready : Opened ∅ (s.reg ∘ reg) := by
    refine ⟨by simp [Closed],?_⟩
    intro i
    rcases level with ⟨_,rfl⟩|rfl <;> simp [s,Live] ; split <;> simp
  have start : Start s ∅ ∅ ∅ (fun _ => 0) :=
    ⟨ready,by simp [s],Finmap.disjoint_empty _,⟨[],trivial,.nil,by simp,rfl⟩,
      Packed.empty _,fun _ => rfl⟩
  exact ⟨s,rfl,start,Blocks.State.initial hs hp j _ level rfl rfl rfl rfl,
    by simp [Over],(fun _ h => by cases h),(fun _ h => by cases h)⟩

def scratch : List (Fin 24) := [2,3,4,6,7,8,9,11,15,16,17,18,19,20,21,22,23]
def wake := (clears scratch).code 0

theorem wake_runs (s : Host 24) (wait : Waiting v d db ids (handles s) m w H mate)
    (eq : s.heap=w ∪ frame) (dis : w.Disjoint frame)
    (p : Point) (x : s.reg 0=.scalar p.1) (y : s.reg 1=.scalar p.2) :
    ∃t,wake.Runs s t 34 s.size ∧ Occupied v d db ids t m w frame H mate ∧
      t.reg 0=.scalar p.1 ∧ t.reg 1=.scalar p.2 := by
  obtain ⟨u,saved,ok⟩ := wait
  obtain ⟨t,run,heap,link,ports⟩ := clear_runs scratch s 0
  have same : handles t=handles s := by
    funext i;fin_cases i
    · exact ports 5
    · exact ports 10
    · exact ports 12
    · exact ports 13
    · exact ports 14
    · exact link
  have xs : t.reg 0=.scalar p.1 := (ports 0).trans x
  have ys : t.reg 1=.scalar p.2 := (ports 1).trans y
  refine ⟨t,run,reframe ok (heap.trans eq) dis (same.trans saved.symm)
    ⟨ok.start.ready.1,?_⟩,xs,ys⟩
  intro i
  have keep (j : Fin 6) := congrFun (same.trans saved.symm) j
  rcases (show i=0 ∨ i=1 ∨ i=5 ∨ i=10 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i∈scratch from
    by fin_cases i <;> decide) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|hit
  · change Live H (t.reg 0);simp [Live,xs]
  · change Live H (t.reg 1);simp [Live,ys]
  · change Live H (t.reg 5);rw [show t.reg 5=u.reg 5 from keep 0];exact ok.start.ready.2 5
  · change Live H (t.reg 10);rw [show t.reg 10=u.reg 10 from keep 1];exact ok.start.ready.2 10
  · change Live H (t.reg 12);rw [show t.reg 12=u.reg 12 from keep 2];exact ok.start.ready.2 12
  · change Live H (t.reg 13);rw [show t.reg 13=u.reg 13 from keep 3];exact ok.start.ready.2 13
  · change Live H (t.reg 14);rw [show t.reg 14=u.reg 14 from keep 4];exact ok.start.ready.2 14
  · rw [Function.comp_apply,ports,ite_eq_left hit];simp [Live]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
