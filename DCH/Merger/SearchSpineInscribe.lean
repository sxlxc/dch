module

public import DCH.Merger.SearchSpineStops
public import DCH.Merger.SearchSpineMarker
import Mathlib.Tactic

/-! Install a public handle on each indicated crossing. Walk the
ordered handles and station records together. Read the public row's
positive homogeneous coordinate to test equality. No lookup table
indexed by a real coordinate is used. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

open Links
variable {g : Store} {d e m : Point} {ps qs : List Point}


open PointerMachine Physical Physical.BridgeCode Physical.BridgeCode.CertificateDifference
open FingerTree.Code Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {heap : Storage} {pub : Point → EndRow} {ids : Markers}
  {names : List ℕ} {vis : List (Point × Ref)}

def columnTest (heap : Storage) (i : ℕ) (x : ℝ) : Bool :=
  match read heap i 0, read heap i 7 with
  | some (.scalar num), some (.scalar den) => decide (num=x*den)
  | _,_ => false

theorem column_test {i : ℕ} {x y : ℝ} (at_ : Column heap (i,y)) :
    columnTest heap i x=decide (y=x) := by
  obtain ⟨den,pos,num,div⟩ := at_
  change read heap i 0=some (.scalar (y*den)) at num
  change read heap i 7=some (.scalar den) at div
  simp [columnTest,num,div,mul_left_inj' pos.ne']

/-- Two list tests, two advances, four pointer or scalar reads,
a multiplication, comparisons, a return frame, and a field write.
Each nonempty step advances at least the station list. -/
def inscribe (heap : Storage) (ids : Markers) :
    List (Point × Ref) → List ℕ → TimeM ℕ Markers
  | [],_ => do TimeM.tick 2; pure ids
  | _::_,[] => do TimeM.tick 2; pure ids
  | (p,ptr)::rest,i::tail => do
    TimeM.tick 18
    if columnTest heap i p.1 then
      let next ← inscribe heap ids rest tail
      pure (Function.update next ptr i)
    else inscribe heap ids rest (i::tail)

def register (g : Store) (heap : Storage) (ids : Markers) (xs : Tape) (names : List ℕ) := do
  let fields ← addresses g xs
  inscribe heap ids fields names

def handles (pub : Point → EndRow) (qs : List Point) := qs.map fun p => (pub p).addr

def Puts (terminal : Point) (qs : List Point) (pub : Point → EndRow) (old out : Markers) :=
  ∀p,out (atGuard terminal p)=if p∈qs then (pub p).addr else old (atGuard terminal p)

theorem inscribe_time : (inscribe heap ids vis names).time≤18*vis.length+2 := by
  induction vis generalizing names with
  | nil => exact le_rfl
  | cons z rest ih =>
    obtain ⟨p,ptr⟩ := z
    cases names with
    | nil => simp [inscribe]
    | cons i tail =>
      have both := @ih tail
      have skip := @ih (i::tail)
      simp only [inscribe,TimeM.time_bind,TimeM.time_tick,List.length_cons]
      split
      · simp only [TimeM.time_bind,TimeM.time_pure]; omega
      · omega

theorem ordered_subset {p q : Point}
    (sorted : (p::ps).Pairwise fun x y => x.1<y.1)
    (jobs : (q::qs).Pairwise fun x y => x.1<y.1) (sub : q::qs⊆p::ps) :
    (q.1=p.1 ∧ q=p ∧ qs⊆ps) ∨ (q.1≠p.1 ∧ q::qs⊆ps) := by
  obtain ⟨first,_⟩ := List.pairwise_cons.mp sorted
  obtain ⟨lead,_⟩ := List.pairwise_cons.mp jobs
  have later : qs⊆ps := by
    intro z m
    rcases List.mem_cons.mp (sub (.tail _ m)) with rfl|k
    · have lt := lead _ m
      rcases List.mem_cons.mp (sub List.mem_cons_self) with rfl|h
      · exact lt.false.elim
      · exact (lt.asymm (first q h)).elim
    · exact k
  rcases List.mem_cons.mp (sub List.mem_cons_self) with eq|h
  · exact .inl ⟨congrArg Prod.fst eq,eq,later⟩
  · exact .inr ⟨(first q h).ne',List.cons_subset.mpr ⟨h,later⟩⟩

end Spine
end DCH.Merger.ReversePatch
