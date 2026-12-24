module

public import DCH.Merger.Machine.LostEqualityProjectQueues
public import DCH.Machine.ArenaProjection

/-! Reclaim both scratch occurrence lists through their saved heads.
Every original heap address survives this step. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode
open scoped Classical

theorem ComparisonRows.thread {h : Storage} {xs} (rows : ComparisonRows h xs) :
    Links h 1 (scratchIds xs) .nil := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    have e : comparisonHead xs=nextAt (scratchIds xs) .nil := by cases xs <;> rfl
    exact ⟨e ▸ rows.2.1,ih rows.2.2.2.2⟩

private theorem scratch_spine {h : Storage} {ids} (link : Links h 1 ids .nil) : Arena.SpineAt (F:=7) 1 h ids := by
  induction ids with
  | nil => trivial
  | cons i is_ ih =>
    exact ⟨fetch link.1,ih link.2⟩

def retireScratch (r : Reg) : Routine R F := .seq 5
  ((.seq (assign (.copy r 188)) (assign (.clear 191)) : Code).code 5) (Arena.sweepFrom 188 7 1)
def reclaimOccurrences : Routine R F := .seq 5 (retireScratch 90) (retireScratch 91)

private theorem retire_scratch (s : Mem) (r : Reg) (ids : List ℕ) (start : s.reg r=nextAt ids .nil)
    (links : Links s.heap 1 ids .nil) (once : ids.Nodup) :
    ∃t,(retireScratch r).Runs s t (4*ids.length+5) s.size ∧ t.heap=Arena.clearedRows s.heap ids ∧
      ∀j : Reg,j.val<188 → t.reg j=s.reg j := by
  let a := (s.put 188 (s.reg r)).put 191 .nil
  have boot : (.seq (assign (.copy r 188)) (assign (.clear 191)) : Code).exec s=some a := rfl
  obtain ⟨t,run,heap,_,_,regs⟩ := Arena.sweepFrom_runs (R:=188) (F:=7) 1 a ids once (scratch_spine links) start rfl
  have full := Routine.seq_runs 5 (Script.sound _ 5 boot).1 run
  refine ⟨t,full.mono (by change 3+1+(4*ids.length+1)≤_;omega) (by change max s.size s.size≤_;simp),heap,?_⟩
  intro j small
  let k : Fin 188 := ⟨j.val,small⟩
  have r188 : j≠188 := by intro eq;subst j;contradiction
  have r191 : j≠191 := by intro eq;subst j;exact (by decide : ¬((191 : Reg).val<188)) small
  exact (regs k).trans (by simp [a,Store.put,r188,r191,show Arena.port k=j from rfl])

theorem reclaim_occurrences (s : Mem) (xs ys : List ℕ) (old : s.reg 90=nextAt xs .nil)
    (new_ : s.reg 91=nextAt ys .nil) (lo : Links s.heap 1 xs .nil) (hi : Links s.heap 1 ys .nil)
    (unique : (xs++ys).Nodup) :
    ∃t,reclaimOccurrences.Runs s t (4*(xs.length+ys.length)+11) s.size ∧ t.heap=Arena.clearedRows s.heap (xs++ys) ∧
      (∀i f,i∉xs++ys → read t.heap i f=read s.heap i f) ∧ ∀j : Reg,j.val<188 → t.reg j=s.reg j := by
  obtain ⟨nd,nd',separate⟩ := List.nodup_append.mp unique
  obtain ⟨u,discard,heap,regs⟩ := retire_scratch s 90 xs old lo nd
  have held (i : ℕ) (m : i∈ys) : read u.heap i 1=read s.heap i 1 := by
    have no : i∉xs := fun hx => separate i hx i m rfl
    simp [heap,FingerTree.Code.read,Arena.clearedRows_lookup,no]
  obtain ⟨t,finish_,last,regs'⟩ := retire_scratch u 91 ys ((regs 91 (by decide)).trans new_) (hi.copy held) nd'
  have all_ := Routine.seq_runs 5 discard finish_
  have smaller : u.size≤s.size := by
    change u.heap.keys.card≤s.heap.keys.card;rw [heap,Arena.clearedRows_keys];exact Finset.card_le_card Finset.sdiff_subset
  have clean : t.heap=Arena.clearedRows s.heap (xs++ys) := by rw [last,heap];simp [Arena.clearedRows]
  exact ⟨t,all_.mono (by omega) (by omega),clean,fun i f ni => by simp [clean,FingerTree.Code.read,Arena.clearedRows_lookup,ni],
    fun j small => (regs' j small).trans (regs j small)⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
