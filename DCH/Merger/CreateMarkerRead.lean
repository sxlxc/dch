module

public import DCH.Merger.CreateScheduleRun
public import DCH.Merger.MarkerScheduleReverse
import Mathlib.Tactic

/-! Read the two exits of each marked site and its forward successor, skipping opposite streaks. At equalities the exits coincide. The scan writes only nonempty gaps. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open Cslib.Algorithms.Lean CreateShortcuts
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace MarkerRead

structure Row where
  first : Point
  last : Point
  next : Option Point

def emit (x y : Point) := if x.1<y.1 then [(x,y)] else []

def Row.columns (u : Row) : List Point := [u.first,u.last]

def Row.runs (u : Row) : List (Point×Point) :=
  emit u.first u.last ++ (match u.next with
    | none => []
    | some v => emit u.last v)

/-- Each row pays for the site and successor reads, comparisons and up to
four list cells including the pair payloads. No sorting pass is needed. -/
def walk : List Row → TimeM ℕ (List Point × List (Point×Point))
  | [] => do
    TimeM.tick 1
    pure ([],[])
  | u::us => do
    TimeM.tick 32
    let (xs,ys) ← walk us
    pure (u.first::u.last::xs,u.runs++ys)

theorem cost (us : List Row) : (walk us).time=32*us.length+1 := by
  induction us with
  | nil => simp [walk]
  | cons u us ih =>
    simp only [walk,TimeM.time_bind,TimeM.time_tick,TimeM.time_pure,List.length_cons,ih]
    omega

theorem result (us : List Row) :
    (walk us).ret=(us.flatMap Row.columns,us.flatMap Row.runs) := by
  induction us <;> simp_all [walk,Row.columns]

theorem count (us : List Row) : (us.flatMap Row.columns).length=2*us.length := by
  induction us <;> simp_all [Row.columns]
  omega

def row (p : Endpoint) (next : Option Point) : Row := ⟨p.toLeft,p.toRight,next⟩

theorem own (p : Endpoint) : emit p.toLeft p.toRight=pairs p.own := by
  cases p <;> simp [emit,SiteEnd.toLeft,SiteEnd.toRight,SiteEnd.own,pairs,MarkerSchedule.emit]
  rename_i c
  by_cases h : c.left.1<c.right.1 <;> simp [h]

theorem between (w : SlabWitness S T H p.toRight q.toLeft) :
    emit p.toRight q.toLeft=pairs (p.between q w) := by
  unfold emit pairs SiteEnd.between MarkerSchedule.emit
  split <;> rfl

def columns (xs : List Endpoint) := xs.flatMap (fun e => [e.toLeft,e.toRight])

theorem marked (xs : List Endpoint) : (columns xs).toFinset=endMarks xs.toFinset := by
  induction xs with
  | nil => simp [columns,endMarks]
  | cons x xs ih =>
    change (x.toLeft::x.toRight::columns xs).toFinset=_
    simp only [List.toFinset_cons,ih,endMarks,Finset.biUnion_insert,SiteEnd.marks,
      Finset.insert_union,Finset.singleton_union]

theorem increasing {xs : List Endpoint} (ord : xs.Pairwise SiteEnd.Ordered) :
    ShortcutGuardScan.Increasing (columns xs) := by
  unfold ShortcutGuardScan.Increasing columns
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x _
    simp [(x.own_schedule (Z:=∅)).order]
  · refine ord.imp ?_
    intro x y xy u hu v hv
    have one := (x.own_schedule (Z:=∅)).order
    have two := x.exits_ordered _ xy
    have three := (y.own_schedule (Z:=∅)).order
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> exact by solve_by_elim [le_trans]

structure Reads (us : List Row) (E : Finset Point) (gs : List Gap) : Prop where
  sorted : ShortcutGuardScan.Increasing (us.flatMap Row.columns)
  names : (us.flatMap Row.columns).toFinset=E
  runs : us.flatMap Row.runs=pairs gs

theorem Reads.append {us vs : List Row} (l : Reads us E gs) (r : Reads vs F hs)
    (ord : ∀x∈E,∀y∈F,x.1≤y.1) : Reads (us++vs) (E∪F) (gs++hs) := by
  constructor
  · rw [List.flatMap_append]
    exact List.pairwise_append.mpr ⟨l.sorted,r.sorted,fun x xm y ym =>
      ord x (l.names ▸ List.mem_toFinset.mpr xm) y (r.names ▸ List.mem_toFinset.mpr ym)⟩
  · rw [List.flatMap_append,List.toFinset_append,l.names,r.names]
  · rw [List.flatMap_append,l.runs,r.runs,pairs,pairs,pairs,List.map_append]

end MarkerRead

end DCH.Merger
