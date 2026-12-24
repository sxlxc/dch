module

public import DCH.Splitter.ProbeDynamicPathTier
import Mathlib.Tactic

/-! Descending into one block costs one binary decision per level. A covered terminal repeats its own comparison on the next query. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

variable {n lo hi k allowance spent : ℕ} {c : ProtectedColoring n} {row : ℕ → α}
  {a : α} {t : Tape α} {test : α → Bool × Bool} {u v : Body α} {p : α}

theorem downward {s : Finger α} (ok : t.Maps n row) (live : Marks n row test c)
    (old : Ready row c lo hi k spent s) (short : k≤allowance)
    (pair : s.body.rows=u.rows++v.rows) (end_ : u.rows.getLast?=some p)
    (l : Cost k (spent+1) u) (r : Cost k (spent+1) v) :
    Sound row c allowance spent (turn t test p ⟨s.base,u⟩ ⟨p,v⟩) := by
  have seq := old.seq
  rw [pair] at seq
  obtain ⟨one,two⟩ := seq.parts
  have before := Nat.le_add_right lo u.rows.length
  have after : lo+u.rows.length≤hi := Nat.le.intro two.1
  rw [old.first,one.last end_]
  apply binary ok live old.valid rfl before after
  · exact fun _ valid => old.restrict (u:=u) short le_rfl after valid one l
  · exact fun _ valid => old.restrict (u:=v) short before le_rfl valid two r

theorem single (ok : t.Maps n row) (live : Marks n row test c)
    (old : Ready row c lo hi k spent ⟨a,u⟩) (nil : u.rows=[]) :
    Sound row c allowance spent (turn t test a ⟨a,.end_⟩ ⟨a,.end_⟩) := by
  have eq := old.seq.1
  change lo+u.rows.length=hi at eq
  rw [nil,List.length_nil] at eq
  exact binary (j:=lo) ok live old.valid old.first le_rfl old.valid.ordered
    (by intro;omega) (by intro;omega)

theorem step (ok : t.Maps n row) (live : Marks n row test c)
    (old : Ready row c lo hi k spent ⟨a,u⟩)
    (cap : Bound c allowance) (short : k≤allowance) :
    Sound row c allowance spent (choose t test a u) := by
  have fee : Cost k spent u := old.steps
  cases u with
  | end_ => rw [choose];exact single ok live old rfl
  | @rise h x =>
    cases x with
    | empty => rw [choose];exact single ok live old rfl
    | single b =>
      rw [choose]
      have seq : Fits row lo hi (b.values false) := by
        have eq := old.seq
        simpa only [Body.rows,values,view,List.flatMap_cons,List.flatMap_nil,List.append_nil] using eq
      rw [show a=row lo from old.first]
      apply old.restrict (u:=.down b) short le_rfl le_rfl old.valid seq
      change h=k ∧ spent=k at fee
      change spent+1+h+1≤2*k+7
      omega
    | tier => exact tier ok live old cap short
  | @strip h ys =>
    cases ys with
    | nil => rw [choose];exact single ok live old rfl
    | cons x xs =>
      rw [choose]
      rw [Cost,List.length_cons] at fee
      apply downward (u:=.down x) (v:=.strip xs) ok live old short rfl (x.last_eq false)
        <;> rw [Cost] <;> omega
  | @down h b =>
    rw [Cost] at fee
    cases h with
    | succ h =>
      rw [choose]
      apply downward (u:=.down (split false b).1) (v:=.down (split false b).2)
        ok live old short (by rw [Body.rows,Block.values];rfl) ((split false b).1.last_eq false)
        <;> rw [Cost] <;> omega
    | zero =>
      have seq : Fits row lo hi (b.values false) := old.seq
      have pos := seq.last (b.last_eq false)
      rw [choose,show b.hi=row hi from pos]
      rw [turn]
      apply rule (j:=lo) (z:=fun _ => .next ⟨row hi,.end_⟩)
        ok live old.valid old.first le_rfl old.valid.ordered (by intro _ _;omega)
      intro direction lt valid
      have eq : lo+1=hi := seq.1
      have end_ : Valid c hi hi := by
        exact ⟨le_rfl,valid.bounded,by
          have := old.valid.lower
          have test_ := probe_spec old.valid le_rfl old.valid.ordered
          rw [direction] at test_
          rw [←eq]
          exact test_.2.lower,valid.upper⟩
      apply old.restrict (u:=.end_) short old.valid.ordered le_rfl end_
      · exact ⟨rfl,by simp [Body.rows]⟩
      · rw [Cost];omega

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
