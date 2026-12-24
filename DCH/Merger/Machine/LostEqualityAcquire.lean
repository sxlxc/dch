module

public import DCH.Merger.Machine.LostEqualitySupportInput

/-! Acquire the two owner cells of a crossing selected by the marker
walk. A hit reads two links. Only the miss branch allocates. Native
programs use a local register bank whose initial contents are arbitrary. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open BridgeCode.Capture
open CertificateDifference (Column Proposal)
open Cslib.Algorithms.Lean
open scoped Classical

def readOwners (h : Storage) (j : ℕ) : TimeM ℕ (Option OwnerPair) := do
  TimeM.tick 4
  pure (do
    let .ptr left ← read h j 8 | none
    let .ptr right ← read h left 3 | none
    return ⟨j,left,right⟩)

theorem OwnerPair.Stored.read_back {o : OwnerPair} {h} (data : o.Stored h) :
    (readOwners h o.publicId).ret=some o ∧ (readOwners h o.publicId).time=4 := by
  simp [readOwners,data.root,data.second]

/-- Native input and output transfers, followed by a branch charge. -/
def birthCost := 6+24+3+1

inductive Support.Acquire (x : Support) (s : Mem) : Option ℕ → Mem → OwnerPair → ℕ → Prop
  | hit {j o} (lookup : (readOwners s.heap j).ret=some o) :
      x.Acquire s (some j) s o ((readOwners s.heap j).time+1)
  | miss {t : Mem} {o : OwnerPair} (run : newEvent.Runs (x.load s) t 24 (s.size+3))
      (pub : t.reg 73=.ptr o.publicId) (left : t.reg 74=.ptr o.first) (right : t.reg 76=.ptr o.second) :
      x.Acquire s none t o birthCost

/-- The operand list contains four input pointers. The walk and the choice
of constructor consume the results of the arithmetic and comparison. -/
structure Shells.Resolve (src : Shells) (s : Mem) (cur stop : Word) (t : Mem)
    (x : Support) (o : OwnerPair) (cost : ℕ) : Prop where
  measure : src.Measured s x
  action : ∃found n,
    (seekMarker s.heap x.num x.den stop 26 cur).ret=some found ∧
    x.Acquire s found t o n ∧
    cost=measureCost+(seekMarker s.heap x.num x.den stop 26 cur).time+n

def resolveCost := measureCost+391+birthCost

/-- A hit retains its public and both private addresses. A birth
records the exact fresh rows plus the four supporting shell fields. -/
def Outcome (s t : Mem) (x : Support) (known : Option OwnerPair) (o : OwnerPair) :=
  match known with
  | some prior => t=s ∧ o=prior
  | none => Allocated s.heap t.heap o.ids ∧ x.Written t.heap o.publicId

theorem Shells.resolve {src : Shells} {s : Mem} {x : Support} {cur stop : Word}
    (measured : src.Measured s x) (known : Option OwnerPair)
    (active : ∀o∈known,o.Active s.heap)
    (seek : (seekMarker s.heap x.num x.den stop 26 cur).ret=some (known.map OwnerPair.publicId))
    (bill : (seekMarker s.heap x.num x.den stop 26 cur).time≤391) :
    ∃t o cost,src.Resolve s cur stop t x o cost ∧ cost≤resolveCost ∧
      o.Active t.heap ∧ Outcome s t x known o := by
  let k := (seekMarker s.heap x.num x.den stop 26 cur).time
  have le : k≤391 := bill
  cases known with
  | none =>
    obtain ⟨t,o,run,al,owners,written,pub,left,right⟩ := new_event_writes s x
    exact ⟨t,o,measureCost+k+birthCost,⟨measured,none,birthCost,seek,.miss run pub left right,rfl⟩,
      Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) le) (Nat.le_refl _),owners,al,written⟩
  | some o =>
    have owners := active o rfl
    obtain ⟨lk,time⟩ := owners.stored.read_back
    refine ⟨s,o,measureCost+k+5,⟨measured,some o.publicId,_,seek,.hit lk,?_⟩,?_,owners,rfl,rfl⟩
    · rw [time]
    · unfold resolveCost birthCost
      omega

end DCH.Merger.Physical.PaperReplace.EqualityIndex
