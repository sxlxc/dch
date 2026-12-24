module

public import DCH.Parametric.RecordKeys
public import DCH.Parametric.LiftChunks
import Mathlib.Tactic

/-! Stream full symbolic arc and range records directly from tagged
primary reports, including the two exterior neighbors of a deletion
window. Every finite boundary owns the two references needed by its
later comparisons after the originating chunk is retired. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
open Parametric Kinetic Cslib.Algorithms.Lean
open scoped Classical

def Key.named (tag : Point→ℕ) : Leaf→Key
  | .zero => .zero | .bottom => .bottom | .top => .top
  | .crossing e => .crossing (Row.ofPoint tag e.left) (Row.ofPoint tag e.right) e.increasing

@[simp] theorem Key.project (tag : Point→ℕ) (a : Leaf) : (named tag a).logical=a := by cases a <;> rfl

theorem Key.named_valid (tag : Point→ℕ) (a : Leaf) : ∀ r∈(named tag a).origin,r.Valid tag := by
  cases a <;> simp [named,origin,Row.Valid,Row.ofPoint]

theorem Key.edge_named (tag : Point→ℕ) (p q : Point) :
    edge (Row.ofPoint tag p) (Row.ofPoint tag q)=named tag (Symbolic.edge p q) := by
  by_cases xy : p.1<q.1 <;> by_cases yx : q.1<p.1 <;> simp [edge,Row.ofPoint,Symbolic.edge,xy,yx,named]

def lower (p : Row) : Option Row→Key | none => .bottom | some q => Key.edge p q
def upper (p : Row) : Option Row→Key | none => .top | some q => Key.edge q p

@[simp] theorem lower_named (tag : Point→ℕ) (p : Point) (q : Option Point) :
    lower (Row.ofPoint tag p) (q.map (Row.ofPoint tag))=Key.named tag (Symbolic.lower p q) := by
  cases q with | none => rfl | some q => exact Key.edge_named ..

@[simp] theorem upper_named (tag : Point→ℕ) (p : Point) (q : Option Point) :
    upper (Row.ofPoint tag p) (q.map (Row.ofPoint tag))=Key.named tag (Symbolic.upper p q) := by
  cases q with | none => rfl | some q => exact Key.edge_named ..

structure Arc where
  line : Row
  lo : Key
  hi : Key

def Arc.named (tag : Point→ℕ) (a : Symbolic.Arc) : Arc :=
  ⟨Row.ofPoint tag a.point,Key.named tag a.lo,Key.named tag a.hi⟩

def arcStream (l r : Option Row) : List Row→TimeM ℕ (List Arc)
  | [] => ⟨[],1⟩
  | p::xs => let z := arcStream (some p) r xs
             ⟨⟨p,lower p (xs.head?.or r),upper p l⟩::z.ret,z.time+12⟩

theorem stream_named (tag : Point→ℕ) (l r : Option Point) (xs : List Point) :
    arcStream (l.map (Row.ofPoint tag)) (r.map (Row.ofPoint tag)) (xs.map (Row.ofPoint tag)) =
      ⟨(Symbolic.arcStream l r xs).ret.map (Arc.named tag),(Symbolic.arcStream l r xs).time⟩ := by
  induction xs generalizing l with
  | nil => rfl
  | cons p ps ih =>
    have tail := ih (some p)
    simp only [Option.map_some] at tail
    have next : (ps.map (Row.ofPoint tag)).head?.or (r.map (Row.ofPoint tag))=(ps.head?.or r).map (Row.ofPoint tag) := by cases ps <;> rfl
    simp only [List.map_cons,arcStream,Symbolic.arcStream,tail,next,lower_named,upper_named,Arc.named]

structure Report where
  points : List Row
  lo : Key
  hi : Key
  arcs : List Arc

def Report.named (tag : Point→ℕ) (r : Symbolic.Report) : Report :=
  ⟨r.points.map (Row.ofPoint tag),Key.named tag r.lo,Key.named tag r.hi,r.arcs.map (Arc.named tag)⟩

def describe (l r : Option Row) : List (List Row)→TimeM ℕ (List Report)
  | [] => ⟨[],1⟩
  | []::xs => let z := describe l r xs; ⟨z.ret,z.time+1⟩
  | (p::ps)::xs =>
    let last := (p::ps).getLastD p
    let right := (xs.head?.bind List.head?).or r
    let arcs := arcStream l right (p::ps)
    let z := describe (some last) r xs
    ⟨⟨p::ps,lower last right,upper p l,arcs.ret⟩::z.ret,arcs.time+z.time+ps.length+12⟩

theorem describe_named (tag : Point→ℕ) (l r : Option Point) (xs : List (List Point)) :
    describe (l.map (Row.ofPoint tag)) (r.map (Row.ofPoint tag)) (xs.map (List.map (Row.ofPoint tag))) =
      ⟨(Symbolic.describe l r xs).ret.map (Report.named tag),(Symbolic.describe l r xs).time⟩ := by
  let f := Row.ofPoint tag
  induction xs generalizing l with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | nil => simp only [List.map_cons,List.map_nil,describe,Symbolic.describe,ih]
    | cons p ps =>
      let right := (xs.head?.bind List.head?).or r
      let last := (p::ps).getLastD p
      have next : ((xs.map (List.map f)).head?.bind List.head?).or (r.map f)=right.map f := by
        cases xs with | nil => rfl | cons x _ => cases x <;> rfl
      have tail := ih (some last)
      have last_ : (f p::ps.map f).getLastD (f p)=f last := by change ((p::ps).map f).getLastD (f p)=_;rw [List.getLastD_map]
      have arcs := stream_named tag l right (p::ps)
      simp only [Option.map_some] at tail
      change describe (l.map f) (r.map f) ((f p::ps.map f)::xs.map (List.map f))=_
      dsimp only [describe,Symbolic.describe]
      rw [next,last_]
      have ac : arcStream (l.map f) (right.map f) (f p::ps.map f)=_ := arcs
      rw [ac,tail]
      simp only [List.map_cons,Report.named,List.length_map]
      change _ = _
      rw [show lower (f last) (right.map f)=Key.named tag (Symbolic.lower last right) from lower_named ..,
        show upper (f p) (l.map f)=Key.named tag (Symbolic.upper p l) from upper_named ..]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys
