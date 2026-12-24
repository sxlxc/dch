module

public import DCH.Parametric.TicketCalls
public import DCH.IntervalTree.ReportWrite

/-! A transferred line ticket stays attached while activity endpoints are
computed and the chunk is installed. There is no inverse-coordinate
dictionary call per reported line. -/

@[expose] public section
noncomputable section
namespace DCH.Parametric.Ticket

open IntervalTree IntervalTree.Maintenance Cslib.Algorithms.Lean
open scoped Classical

abbrev NamedArc := ℕ × Arc

def arcs (prev next : Option Point) : List Named → TimeM ℕ (List NamedArc)
  | [] => ⟨[],1⟩
  | (p,i)::xs =>
    let z := arcs (some p) next xs
    let following := (xs.head?.map Prod.fst).or next
    ⟨(i,⟨p,lowerEnd p following,upperEnd p prev⟩)::z.ret,z.time+9⟩

theorem arcs_ok (id : Point → ℕ) (prev next : Option Point) (xs : List Point) :
    let report := arcs prev next (named id xs)
    report.ret = (arcStream prev next xs).ret.map (fun a => (id a.point,a)) ∧ report.time=9*xs.length+1 := by
  induction xs generalizing prev with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨data,work⟩ := ih (some p)
    have first : ((named id ps).head?.map Prod.fst) = ps.head? := by cases ps <;> rfl
    change ((id p,⟨p,_,_⟩)::(arcs (some p) next (named id ps)).ret = _) ∧
      (arcs (some p) next (named id ps)).time+9=_
    unfold named at first
    rw [first,data,work]
    exact ⟨rfl,by simp; omega⟩

def toEdits (I : Range) (u : ℕ) (xs : List NamedArc) : List Edit :=
  xs.map (fun (i,a) => (i,some ⟨(Sentinels.encode I.lo,Sentinels.encode I.hi),⟨u,a.lo,a.hi⟩⟩))

def submit {H D} (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H)
    (I : Range) (xs : List NamedArc) : TimeM ℕ (Mutable H) :=
  let home := location s (Sentinels.encode I.lo) (Sentinels.encode I.hi)
  match home.ret with
  | none => ⟨s,home.time+1⟩
  | some u =>
    let written := writeAll hp point s (toEdits I u xs)
    ⟨written.ret,home.time+3*xs.length+written.time+1⟩

theorem submit_eq {H D} (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H)
    (I : Range) (id : Point → ℕ) (xs : List Arc) :
    submit hp point s I (xs.map (fun a => (id a.point,a))) = writeChunk hp point id s I xs := by
  cases e : (location s (Sentinels.encode I.lo) (Sentinels.encode I.hi)).ret <;>
    simp [submit,writeChunk,toEdits,blockEdits,Function.comp_def,e]

theorem submit_stream {H D} (hp : VerticalHeap H D) (point : ℕ → Point) (s : Mutable H)
    (I : Range) (id : Point → ℕ) (prev next : Option Point) (xs : List Point) :
    submit hp point s I (arcs prev next (named id xs)).ret =
      writeChunk hp point id s I (arcStream prev next xs).ret := by
  rw [(arcs_ok ..).1,submit_eq]

end DCH.Parametric.Ticket
