module
public import DCH.Unified.Merger.TwoPhaseEngine.AccessReads
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Access
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open PerturbCmp Filter Shadow SymbolicApply
open TieBookWrapper (Heap)
open scoped Classical

/-- New line descriptors may be allocated arbitrarily late. Only their
point coordinates enter the comparison, and those come from a finite heap. -/
def Known (h : Heap) (v : Loc) := TaggedPointRow h v.cache v.point

def Visible (h : Heap) (b : BoundRec) :=
  ∀ l ∈ b.line, Known h l.a ∧ Known h l.b ∧ (∀ v ∈ l.hitA, Known h v) ∧
    ∀ v ∈ l.hitB, Known h v

private abbrev Index (h : Heap) := ↥h.keys

private def sample (h : Heap) (v : Loc) (i : Index h) :=
  if e : ∃ w, Known h w ∧ w.cache = i.val then e.choose else v

private theorem represent {h : Heap} {w : Loc} (v : Loc) (read : Known h w) :
    ∃ i : Index h, (sample h v i).point = w.point := by
  have m : w.cache ∈ h.keys := by
    obtain ⟨_,lk,_⟩ := read
    exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
  have e : ∃ a, Known h a ∧ a.cache = w.cache := ⟨w,read,rfl⟩
  refine ⟨⟨w.cache,m⟩,?_⟩
  rw [sample,dite_eq_left e]
  exact Scan.cache_eq e.choose_spec.1 (by rw [e.choose_spec.2];exact read)

private def Correct (high : Bool) (v : Loc) (n : Option Loc) (l : Line) (τ : Params) :=
  ∀ z, l.exitAt τ z → (l.a.eval τ).1 < (l.b.eval τ).1 →
    (∀ w ∈ n, Directed high (v.eval τ) (w.eval τ)) →
    (value high v n (some l) = true ↔ shadowAt high v n τ z)

theorem accurate (h : Heap) (high : Bool) (v : Loc) (n : Option Loc) :
    ∀ᶠ τ in levels, ∀ b, Visible h b → Accurate high v n b τ := by
  let line := fun (a b q : Index h) (r : Option (Index h)) =>
    (⟨0,sample h v a,sample h v b,some (sample h v q),r.map (sample h v),none⟩ : Line)
  have all : ∀ᶠ τ in levels, ∀ a b q r, Correct high v n (line a b q r) τ :=
    eventually_all.mpr fun a => eventually_all.mpr fun b => eventually_all.mpr fun q =>
      eventually_all.mpr fun r => value_correct high v n _
  filter_upwards [all] with τ ok
  intro bound vis l m
  obtain ⟨a,b,q,r⟩ := vis l m
  obtain ⟨i,ei⟩ := represent v a
  obtain ⟨j,ej⟩ := represent v b
  rcases l with ⟨addr,a,b,_|u,_|w,route⟩
  · simp [Line.exitAt]
  · simp [Line.exitAt]
  · obtain ⟨k,ek⟩ := represent v (q u rfl)
    simpa [Correct,line,Line.exitAt,value,Loc.eval,ei,ej,ek] using ok i j k none
  obtain ⟨k,ek⟩ := represent v (q u rfl)
  obtain ⟨p,ep⟩ := represent v (r w rfl)
  simpa [Correct,line,Line.exitAt,value,Loc.eval,ei,ej,ek,ep] using ok i j k (some p)

end DCH.Unified.Merger.TwoPhaseEngine.Access
