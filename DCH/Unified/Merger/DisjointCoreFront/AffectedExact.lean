module
public import DCH.Unified.Merger.DisjointCoreFront.ReadSlots
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical


open DisjointCore
variable {x : Data} {root : ℕ} {h g : Heap} {tab : IncidentTable} {v : Loc} {i : ℕ}

def linkedCut (x : Data) (v : Loc) :=
  (x.cuts v.side).find? fun c => some c.addr == v.shortcut

def affected (x : Data) (v : Loc) (i : ℕ) : Prop :=
  (∃ z ∈ x.both, (OriginAt z true v ∨ OriginAt z false v) ∧ i = z.addr) ∨
  i ∈ hitList (x.archive (!v.side)) (x.segment v.side v) ∨
  ∃ c ∈ linkedCut x v, i ∈ hitList (x.archive (!v.side)) c.edge

theorem shortcut_exact (a : LiveGraph x root h g tab) (v : Loc) :
    i ∈ (shortcutHits x v).read ↔ ∃ c ∈ linkedCut x v, i ∈ hitList (x.archive (!v.side)) c.edge := by
  change i ∈ HitSites.read (((linkedCut x v).map Cut.hitSites).getD noHits) ↔ _
  cases e : linkedCut x v with
  | none => simp [HitSites.blank]
  | some c =>
    have m : c ∈ x.cuts v.side := List.mem_of_find?_eq_some e
    simpa using (a.hits.shortcut v.side c m).mem_iff (a:=i)

theorem hitWords (l : HitSites) :
    Word.ptr i ∈ [optPtr (l 0),optPtr (l 1),optPtr (l 2),optPtr (l 3)] ↔ i ∈ l.read := by
  have opt (u : Option ℕ) : Word.ptr i = optPtr u ↔ u = some i := by
    cases u <;> simp [optPtr,eq_comm]
  simp only [HitSites.read,List.mem_filterMap,List.mem_ofFn,Function.id_def]
  simp only [List.mem_cons,List.not_mem_nil,or_false,opt]
  constructor
  · rintro (e|e|e|e)
    · exact ⟨_,⟨0,rfl⟩,e⟩
    · exact ⟨_,⟨1,rfl⟩,e⟩
    · exact ⟨_,⟨2,rfl⟩,e⟩
    exact ⟨_,⟨3,rfl⟩,e⟩
  rintro ⟨_,⟨j,rfl⟩,e⟩
  fin_cases j
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (.inl e))
  exact .inr (.inr (.inr e))

theorem slot_exact (live : LiveGraph x root h g tab) (m : v ∈ x.all) (i : ℕ) :
    Word.ptr i ∈ (slotValues (tab v) (shortcutHits x v)).drop 4 ↔ affected x v i := by
  obtain ⟨b,n⟩ : ∃ b, v ∈ x.lane b :=
    (List.mem_append.mp m).elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp n
  have side := ((live.graph.lanes b).cells _ hj).1
  have ln : (x.lane b)[j] ∈ x.lane ((x.lane b)[j].side) := by rw [side];exact n
  let w := (x.lane b)[j]
  let s := tab w
  let l := s.hitSites
  let c := shortcutHits x w
  change Word.ptr i ∈ optPtr (Origins.get s true) :: optPtr (Origins.get s false) ::
    ([optPtr (l 0),optPtr (l 1),optPtr (l 2),optPtr (l 3)] ++
      [optPtr (c 0),optPtr (c 1),optPtr (c 2),optPtr (c 3)]) ↔ affected x w i
  have opt (u : Option ℕ) : Word.ptr i = optPtr u ↔ u = some i := by
    cases u <;> simp [optPtr,eq_comm]
  rw [List.mem_cons,List.mem_cons,List.mem_append,hitWords,hitWords,opt,opt,
    live.origins _ m true i,live.origins _ m false i,(live.hits.segment _ _ ln).mem_iff,
    shortcut_exact live,affected]
  grind

end DCH.Unified.Merger.DisjointCoreFront
