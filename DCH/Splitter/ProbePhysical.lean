module

public import DCH.Splitter.ProbeNoDivision
import Mathlib.Tactic

/-! Each charged trial admits an actual floor-free scalar run. The same endpoints and separator callbacks drive all retries. Every successful split reads its final candidate through the recovered leaf pointer. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


variable {w : Span L} {col later : ProtectedColoring w.size} {a b : ι → Bool × Bool}

def divisionFree (ports : Ports L) (e : Ends w) (a b : ι → Bool × Bool) (k : ℕ) :
    Option ℕ × ℕ :=
  let old := frame ports e a k
  let new := frame ports e b k
  let z := Replay.execute old.1 new.1 (Replay.powers (k+1)) k (.old (Replay.start w.size)) none
  (z.1,old.2+new.2+3*(k+1)+1+z.2)

theorem division_free (keys : Ranked L) (ports : Ports L) (e : Ends w)
    (hm : col.Shrinks later) (before : Local w col a) (after : Local w later b)
    {k : ℕ} (pos : 0<k) :
    let z := divisionFree ports e a b k
    let upper := pass ports e a b k
    Replay.Make 1 [] (k+1) (2^(k+1)) (Replay.powers (k+1)) (3*(k+1)+1) ∧
      z.1=upper.1 ∧ z.2≤upper.2 := by
  have old := (snapshot_spec keys e k (col:=col) (prev:=(w.pad col).inspect) (fun _ => rfl)).1
  have new := (snapshot_spec keys e k (col:=later) (prev:=(w.pad later).inspect) (fun _ => rfl)).1
  rw [←frame_eq keys ports e before] at old
  rw [←frame_eq keys ports e after] at new
  obtain ⟨prep,eq,cost⟩ := Replay.no_division pos hm old new
  dsimp only [divisionFree,pass]
  exact ⟨prep,eq,by omega⟩

/-- The constant charge per scalar trial includes one allocation per
power and at most one unpacking pass over this stack. -/
def bounded (ports : Ports L) (e : Ends w) (a b : ι → Bool × Bool) (k : ℕ) : Option ℕ × ℕ :=
  let old := frame ports e a k
  let new := frame ports e b k
  let z := Replay.execute old.1 new.1 (Replay.powers (k+1)) k (.old (Replay.start w.size)) none
  (z.1,old.2+new.2+32*k+8)

def repeated (ports : Ports L) (e : Ends w) (a b : ι → Bool × Bool) :
    ℕ → ℕ → Option ℕ × ℕ
  | 0,_ => (none,0)
  | fuel+1,k =>
    let z := bounded ports e a b k
    match z.1 with
    | some i => (some i,z.2)
    | none =>
      let next := repeated ports e a b fuel (2*k)
      (next.1,z.2+next.2)

theorem repeated_eq (keys : Ranked L) (ports : Ports L) (e : Ends w)
    (hm : col.Shrinks later) (before : Local w col a) (after : Local w later b) (fuel k : ℕ)
    (pos : 0<k) :
    repeated ports e a b fuel k=resolve ports e a b fuel k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    have eq : bounded ports e a b k=pass ports e a b k :=
      Prod.ext (division_free keys ports e hm before after pos).2.1 rfl
    rw [repeated,resolve]
    dsimp only
    rw [eq]
    cases (pass ports e a b k).1
    · dsimp only
      rw [ih _ (by omega)]
    · rfl

def physical (ports : Ports L) (s : Closed w col) (hm : col.Shrinks later)
    (a b : ι → Bool × Bool) : Outcome w later × ℕ :=
  let scan := run (s.position.shrink (Span.pad_changes hm))
  match scan.reply with
  | .pause next _ => (.pause ⟨s.ends,next⟩,scan.rounds)
  | .found _ _ =>
    let res := repeated ports s.ends a b (2*w.size+8) 1
    match res.1 with
    | none => (.invalid,scan.rounds+res.2)
    | some j =>
      let leaf := find t (w.base+j-1) L.rootHeight s.ends.first s.ends.last
      (.split leaf.1,scan.rounds+res.2+leaf.2+3)

theorem physical_eq (keys : Ranked L) (ports : Ports L) (s : Closed w col)
    (hm : col.Shrinks later) (before : Local w col a) (after : Local w later b) :
    physical ports s hm a b=select s hm (w.pad col).inspect (w.pad later).inspect := by
  rw [←pointed_eq keys ports s hm before after]
  unfold physical
  simp only [repeated_eq keys ports s.ends hm before after _ 1 (by decide)]
  rfl

end Interval
end DCH.OracleArray.ProbeTree
