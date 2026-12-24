module

public import DCH.Merger.Machine.LostEqualityRepair
public import DCH.Merger.Machine.ReplaceAllocatedScene

/-! Extend the old cache to the combined domain of both generations on
the exact heap after the source splice, bridge purge and room allocation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle.Creation SharedHandle.Alignment BridgeCode
open Historical LostEquality EqualityIndex
open scoped Classical

variable {was : Storage} {s t : Mem} {I : Inputs} {d : Bool} {pivot : Point} {L : List Point}
  {dir l r : ℕ} {A B : List Cell} {es : List Item} {xs : List Cell} {slots : Bool→Point→Bool→Option ℕ}
  {post : SplicePost was s I d pivot L dir l r A B es xs slots} {prior room : Point→Bool→ℕ}

def roomDomain (old new_ : List Cell) : Set Point := {q | q∈old.map Cell.point ∨ q∈new_.map Cell.point}

theorem BridgeEntry.carried_cache (entry : BridgeEntry post prior t room) {log : Log} (side : Bool)
    (old : Cache was {q | q∈(A++B).map Cell.point} (fun q => prior q true) side log)
    (owners : ∀x∈log,x.1.1∈(A++B).map Cell.point) :
    Cache t.heap (roomDomain (A++B) (post.chain false++post.chain true)) (fun q => room q true) side log := by
  intro p m g
  by_cases past : p∈(A++B).map Cell.point
  · have copy := entry.readRoom p past true (field side g) (by cases side <;> cases g <;> decide)
    exact ⟨fun i mi => copy _ ((old p past g).1 i mi),fun no => copy _ ((old p past g).2 no)⟩
  · have fresh := entry.newRooms p (m.resolve_left past) past
    exact ⟨fun i mi => (past (owners _ mi)).elim,fun _ => fresh.2 _ (by cases side <;> cases g <;> decide)⟩

theorem BridgeEntry.archive_cache (entry : BridgeEntry post prior t room) {regs : Fin 10→Word}
    (ready : Ready ⟨regs,was⟩ I dir l r A B es) (side : Bool)
    {S G} {table : CandidateTable S} {a b : SiteEnd S (I.side side).toFinset G} {ss : Sites table a b}
    (row : EdgeEquality S (I.side side).toFinset G→EndRow) (faces : ∀e,Facing e (row e).pair)
    (old : Cache was {q | q∈(A++B).map Cell.point} (fun q => prior q true) side (logOf row ss)) :
    Cache t.heap (roomDomain (A++B) (post.chain false++post.chain true)) (fun q => room q true) side (logOf row ss) := by
  apply entry.carried_cache side old
  intro x mx
  have mem := List.mem_toFinset.mp (log_support faces mx)
  rw [List.map_append,List.mem_append]
  cases side
  · exact .inl (ready.left ▸ mem)
  · exact .inr (ready.right ▸ mem)

end DCH.Merger.Physical.PaperReplace
