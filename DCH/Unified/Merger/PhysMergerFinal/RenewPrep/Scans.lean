module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Collect

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Micro Code Split)
open FingerTree24Mut (Step)
open SymbolicCreate DisjointCore
open InitLane

def point (w : Word) : Payload := ![.scalar 0,w,.nil]
def laneFields (_ : ℕ) (r : Row) (p : Payload) := p = point (r 2)
def laneRead : Micro := .seqList [.const 0 2,.read 0 2 3,.clear 4,.read 0 1 0]

theorem laneReader (f : Heap) : Reader laneRead f laneFields 1 := by
  intro s i r p inc cur lk hp
  subst p
  have ev : laneRead.exec s = some (loaded s (r 1) (point (r 2))) := by
    simp +decide [laneRead,Step.seqList,Step.exec,loaded,point,Store.put,cur,inc _ _ lk]
  exact (Step.sound _ _ ev).1.mono (by decide) le_rfl

def endField (high : Bool) : Fin 10 := if high then 3 else 2

/-- The archive cursor is forward and fenced by an exclusive stop.
Each visited site supplies its chosen endpoint's tagged-point pointer. -/
def markerFields (high : Bool) (f : Heap) (_ : ℕ) (r : Row) (p : Payload) :=
  ∃ i b, r (endField high) = .ptr i ∧ f.lookup i = some b ∧ p = point (b 1)

def archiveRead (high : Bool) : Micro := .seqList
  [.const 0 2,.read 0 (endField high) 3,.read 3 1 3,.clear 4,.read 0 1 0]

theorem markerReader (high : Bool) (f : Heap) :
    Reader (archiveRead high) f (markerFields high f) 1 := by
  intro s i r p inc cur lk hp
  obtain ⟨a,b,ptr,rd,rfl⟩ := hp
  have ev : (archiveRead high).exec s = some (loaded s (r 1) (point (b 1))) := by
    simp +decide [archiveRead,Step.seqList,Step.exec,loaded,point,Store.put,cur,inc _ _ lk,
      ptr,inc _ _ rd]
  exact (Step.sound _ _ ev).1

/-- A band's reverse guard thread borrows surviving cuts.
Field 0 points to the live cut, field 1 to the previous guard,
and fields 2 and 3 to the symbolic extent endpoints. -/
def guardRecord (_ : ℕ) (r : Row) (p : Payload) := p = ![r 0,r 2,r 3]
def guardRecordRead : Micro := .seqList [.read 0 0 2,.read 0 2 3,.read 0 3 4,.read 0 1 0]

theorem guardReader (f : Heap) : Reader guardRecordRead f guardRecord 1 := by
  intro s i r p inc cur lk hp
  subst p
  have ev : guardRecordRead.exec s = some (loaded s (r 1) ![r 0,r 2,r 3]) := by
    simp +decide [guardRecordRead,Step.seqList,Step.exec,loaded,Store.put,cur,inc _ _ lk]
  exact (Step.sound _ _ ev).1.mono (by decide) le_rfl

def pointWords (vs : List Loc) := vs.map (fun v => point (.ptr v.cache))

/-- Field 1 retains the successor outside a live lane slice. -/
def Lane (f : Heap) (stop : Word) : List Loc → Prop
  | [] => True
  | v::vs =>
    (∃ r, f.lookup v.addr = some r ∧ r 2 = .ptr v.cache ∧
      r 1 = (if vs.isEmpty then stop else first vs)) ∧
    TaggedPointRow f v.cache v.point ∧ Word.ptr v.addr ≠ stop ∧ Lane f stop vs

def head (vs : List Loc) (stop : Word) := if vs.isEmpty then stop else first vs

theorem Lane.chain {f : Heap} {stop : Word} {vs : List Loc} (a : Lane f stop vs) :
    Chain f laneFields 1 stop (head vs stop) (pointWords vs) := by
  induction vs with
  | nil => exact .done
  | cons v vs ih =>
    obtain ⟨⟨r,lk,c,n⟩,_,off,tail⟩ := a
    exact .more off lk (by simp [laneFields,c]) (n.symm ▸ ih tail)

theorem Lane.points {f : Heap} {stop : Word} {vs : List Loc} (a : Lane f stop vs) :
    List.Forall₂ (fun p v => ∃ i, p = point (.ptr i) ∧ TaggedPointRow f i v)
      (pointWords vs) (vs.map Loc.point) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih => exact .cons ⟨v.cache,rfl,a.2.1⟩ (ih a.2.2.2)

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
