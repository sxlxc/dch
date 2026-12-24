module
public import DCH.Unified.Merger.PhysMergerFinal.RenewPrep.Block

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.RenewPrep
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open TieBookWrapper (Heap Row Mem Micro Code Split)
open FingerTree24Mut (Step)
open DisjointCore DisjointCoreBack SymbolicCreate DisjointCoreCreate

def laneTail (vs : List Loc) := (vs.map Loc.addr).getLast?
def trimmed (f : Heap) (vs : List Loc) := updField f (laneTail vs) 1 .nil

def SavedNext (f : Heap) (o : Option ℕ) (w : Word) : Prop :=
  match o with
  | none => w = .nil
  | some i => ∃ r, f.lookup i = some r ∧ r 1 = w

def saveNext : Micro := .ifEq 11 8 (.clear 12) (.read 11 1 12)
def trim : Code := .seq 8 (saveNext.toRoutine 8) (poke 11 1 8)

theorem trim_runs {s : Mem} {a f : Heap} {vs : List Loc} {after_ : Word}
    (part : Split s.heap a f) (saved : SavedNext f (laneTail vs) after_)
    (last : s.reg 11 = optPtr (laneTail vs)) (nil : s.reg 8 = .nil) :
    ∃ t, trim.Runs s t 5 s.size ∧ Split t.heap a (trimmed f vs) ∧
      t.reg 12 = after_ ∧ t.reg 11 = optPtr (laneTail vs) ∧ t.reg 6 = s.reg 6 := by
  let u := s.put 12 after_
  have ev : saveNext.exec s = some u := by
    cases e : laneTail vs with
    | none =>
      have eq : after_ = .nil := by simpa [SavedNext,e,eq_comm] using saved
      simp [saveNext,Step.exec,last,nil,e,optPtr,u,eq]
    | some i =>
      obtain ⟨r,lk,val⟩ := (show ∃ r, f.lookup i = some r ∧ r 1 = after_ by
        simpa [SavedNext,e] using saved)
      simp [saveNext,Step.exec,last,nil,e,optPtr,Split.baseSub part _ _ lk,val,u]
  have live : Live f (laneTail vs) := by
    intro i e
    obtain ⟨_,lk,_⟩ := (show ∃ r, f.lookup i = some r ∧ r 1 = after_ by
      simpa [SavedNext,e] using saved)
    exact Finmap.mem_of_lookup_eq_some lk
  have inc : Live s.heap (laneTail vs) := by
    intro i e
    rw [part.eq,Finmap.keys_union]
    exact Finset.mem_union_right _ (live i e)
  have cur : u.reg 11 = optPtr (laneTail vs) := by simp +decide [u,Store.put,last]
  have nil' : u.reg 8 = .nil := by simp +decide [u,Store.put,nil]
  have go := poke_runs (s:=u) (src:=11) (dst:=8) 1 cur nil' nil' inc
  have first : (saveNext.toRoutine 8).Runs s u 2 s.size := (Step.sound _ _ ev).1
  have eq : updField s.heap (laneTail vs) 1 .nil = a ∪ trimmed f vs := by
    rw [part.eq,rows_union_comm part.sep,updField_union_left _ _ (rows_disjoint_comm part.sep)
      (fun i e => Finmap.mem_keys.mp (live i e))]
    unfold trimmed
    apply rows_union_comm
    exact TieBookWrapper.sepKeys (updField_keys ..) (rows_disjoint_comm part.sep)
  exact ⟨_,(Routine.seq_runs 8 first go).mono le_rfl (max_le le_rfl le_rfl),
    ⟨eq,rows_disjoint_comm (TieBookWrapper.sepKeys (updField_keys ..) (rows_disjoint_comm part.sep))⟩,
    (by simp [u,Store.put]),cur,by simp +decide [u,Store.put]⟩

theorem Lane.toPath {f : Heap} {vs : List Loc} (a : Lane f .nil vs) : Cuts.path f vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨r,lk,cache,next⟩,pt,_,tail⟩ := a
    exact ⟨⟨r,lk,by cases vs <;> exact next,cache⟩,pt,ih tail⟩

end DCH.Unified.Merger.PhysMergerFinal.RenewPrep
