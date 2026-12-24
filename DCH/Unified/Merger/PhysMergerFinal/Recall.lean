module
public import DCH.Unified.Merger.PhysMergerFinal.Payload
import Mathlib.Tactic

/-! Old crossing descriptors can contain the cache address of the retired
pivot. Save its key, coordinates and tag before opening, even for a tie
change. The saved key is compared as a word and is never dereferenced. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {r k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
    {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
    (w : Work r I J K G u b flip p xs h f s out)

theorem Work.old_row {v : Loc} (mv : v ∈ w.x.all) :
    (∃ row, s.heap.lookup v.addr = some row ∧ row 2 = .ptr v.cache) ∧
    SymbolicCreate.TaggedPointRow h v.cache v.point := by
  obtain ⟨_,_,post⟩ := w.post.slab
  obtain ⟨_,_,_,live,ov⟩ := post.input
  obtain ⟨_,lk,e,_⟩ := (SpineCore.Extract.viewed live ov mv).1
  obtain ⟨_,rd,eq⟩ := ov.rows _ _ (live.placed.cache _ (List.mem_toFinset.mpr mv))
  exact ⟨⟨_,w.post.input.read lk,e⟩,_,rd,
    (eq 0).resolve_right (by rintro ⟨_,bad,_⟩; contradiction),
    (eq 1).resolve_right (by rintro ⟨_,bad,_⟩; contradiction),
    (eq 2).resolve_right (by rintro ⟨_,bad,_⟩; contradiction)⟩

theorem Work.pivot :
    w.a.pivot.addr = u p ∧ w.a.pivot ∈ w.x.all := by
  obtain ⟨_,_,post⟩ := w.post.slab
  exact ⟨post.pivot,inAll (anchor_lane post.near (show w.a.pivot ∈ [w.lo,w.a.pivot,w.hi] by simp))⟩

abbrev RecallWidth := CursorWidth + 1 + 3
abbrev RecallMem := Store RecallWidth 10
def oldKey (v : Loc) : Fin 1 → Word := fun _ => .ptr v.cache
def oldFields (v : Loc) : Fin 3 → Word :=
  ![.scalar v.point.pt.1,.scalar v.point.pt.2,.scalar v.point.tag.code]
def record (t : CursorMem) (v : Loc) : RecallMem := (t.extend (oldKey v)).extend (oldFields v)
def recallArg (i : Fin 140) := Fin.castAdd 3 (Fin.castAdd 1 (cursorArg i))

def lookupKey : Fin 1 → FrontWire.Source CursorWidth := fun _ => .read (cursorArg 0) 2
def lookupFields : Fin 3 → FrontWire.Source (CursorWidth+1) :=
  fun i => .read (Banks.right CursorWidth 1 0) (Fin.castLE (by decide : 3 ≤ 10) i)
def savePivot : Routine RecallWidth 10 :=
  .seq (recallArg 19) ((FrontWire.fill lookupKey).bank 3) (FrontWire.fill lookupFields)

theorem Work.recall_runs {s₀ : CursorMem}
    (w : Work r I J K G u b flip p xs h f s₀.base out)
    (arg : s₀.reg (cursorArg 0) = .ptr (u p)) (a : Fin 1 → Word) (c : Fin 3 → Word) :
    savePivot.Runs ((s₀.extend a).extend c) (record s₀ w.a.pivot) 9 s₀.size := by
  obtain ⟨addr,mem⟩ := w.pivot
  obtain ⟨⟨row,rd,key⟩,tag,lk,x,y,z⟩ := w.old_row mem
  have first : FrontWire.Load s₀ lookupKey (oldKey w.a.pivot) := by
    intro i
    exact ⟨_,_,arg.trans (congrArg Word.ptr addr.symm),rd,key⟩
  have second : FrontWire.Load (s₀.extend (oldKey w.a.pivot)) lookupFields (oldFields w.a.pivot) := by
    intro i
    refine ⟨w.a.pivot.cache,tag,?_,w.post.input.read lk,?_⟩
    · exact Banks.right_reg s₀.reg (oldKey w.a.pivot) s₀.heap 0
    fin_cases i
    · exact x
    · exact y
    · exact z
  exact (Routine.seq_runs (recallArg 19) ((FrontWire.fill lookupKey).bank_runs c
    (FrontWire.fill_runs first a)) (FrontWire.fill_runs second c)).mono le_rfl (max_le le_rfl le_rfl)

def capture (flip side : Bool) : Routine RecallWidth 10 :=
  .seq (recallArg 19) savePivot (((prepare flip side).bank 1).bank 3)

def overhead (a : ℕ) := 10 + a
abbrev captureRate := overhead fullRate
theorem recallRoom : R_core ≤ RecallWidth :=
  cursorRoom.trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

private theorem withSnapshot (a n : ℕ) : 9 + 1 + a*(1+n) ≤ (10+a)*(1+n) := by
  rw [Nat.add_mul]
  omega

private theorem compose {s : CursorMem} {a₀ : Fin 1 → Word} {c : Fin 3 → Word} {v : Loc} {a n cap : ℕ}
    {p : Routine CursorWidth 10} {mid : CursorMem}
    (save : savePivot.Runs ((s.extend a₀).extend c) (record s v) 9 s.size)
    (go : p.Runs s mid (a*(1+n)) cap) :
    (Routine.seq (recallArg 19) savePivot ((p.bank 1).bank 3)).Runs ((s.extend a₀).extend c)
      (record mid v) (overhead a*(1+n)) cap := by
  have run := (p.bank 1).bank_runs (oldFields v) (p.bank_runs (oldKey v) go)
  exact (Routine.seq_runs (recallArg 19) save run).mono (withSnapshot ..) (max_le go.input_size le_rfl)

set_option maxRecDepth 4096 in
/-- The pivot is saved in four registers. There is no assumption about
what the machine will allocate at the former address of its cache. -/
theorem capture_runs {D : Directory} {s : CursorMem} (a₀ : Fin 1 → Word) (c : Fin 3 → Word)
    (rep : Ready D r I K u k h) (edit : PerturbedEdit I K b p xs J G flip)
    (sp : Split s.heap h f) (ptr : s.reg (cursorArg 0) = .ptr (u p))
    (top : s.reg (cursorArg 9) = .ptr r)
    (dir : DirStored10 D f (I.points ∪ xs.toFinset))
    (pkt : Supplied D f (s.reg (cursorArg 1)) flip xs) :
    let work := captureRate*(1+xs.length)
    let cap := space*(volume I + xs.length) + f.keys.card
    ∃ (mid : CursorMem) (out : Memory)
      (w : Work r I J K G u b flip p xs h f s.base out),
      (capture flip b).Runs ((s.extend a₀).extend c) (record mid w.a.pivot) work cap ∧
      SweepAudit (capture flip b) ((s.extend a₀).extend c) (record mid w.a.pivot) work cap ∧
      (prepare flip b).Runs s mid (fullRate*(1+xs.length)) cap ∧
      Nonempty (Enclosed w mid) := by
  intro work cap
  obtain ⟨mid,run,_,out,w,post⟩ := prepare_runs (s:=s) rep edit sp ptr top dir pkt
  have first := w.recall_runs ptr a₀ c
  have total := compose first run
  exact ⟨mid,out,w,total,sweep_audit total,run,post⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
