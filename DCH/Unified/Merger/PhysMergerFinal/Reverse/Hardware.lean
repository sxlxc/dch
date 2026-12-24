module
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Stack
public import DCH.Unified.Merger.TwoPhaseEngine.PackChanges
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion CertRefine ArchiveWindow
open DCH.Unified.JoinDelete Cleanup

open FingerTree24Mut (Step)
open Second.Direction (Keeps bit)
variable {S T : Finset Point} {H D : Finset Shortcut} {tab : CandidateTable T}
    {blocks old : List (HeldSegment S D tab)} {x : Data} {side : Bool} {τ : Params}
    {d f h base : Heap} {s t : State} {bs : List (SiteBand S T H)}
    {w : Word} {zs prior : List SiteData} {pins : List ℕ}

/-- An ordinary row is relinked without inspecting or changing its splitter. -/
def pass : Step R_tp 10 := .seq Fusion.retain (.clear (slot (cell 32)))

def round : Machine := .seq (port 27) (rRead (slot (arg 3)) 7 (port 0))
  (ifEq (port 0) (slot (arg 9)) (pass.toRoutine (port 27)) Second.Direction.body)

def scan : Machine := repeatWhileNeq (slot (arg 3)) (slot (arg 9)) (port 27) round
def routine : Machine := .seq (port 27) (rClear (slot (cell 25))) scan

theorem ordinary {p : Word} {z : SiteData}
    (cur : saved s (arg 3) = .ptr z.addr) (zero : saved s (arg 9) = .nil)
    (head : s.heap.lookup z.addr = some (siteRow z p w)) :
    ∃ v, round.Runs s v 16 s.size ∧ v.heap = s.heap.insert z.addr (siteRow z p (saved s (cell 31))) ∧
      saved v (arg 3) = w ∧ saved v (cell 31) = .ptr z.addr ∧ saved v (arg 9) = .nil ∧
      saved v (cell 25) = saved s (cell 25) ∧ Keeps s v ∧ bit v = false := by
  let u := s.put (port 0) .nil
  have bank : saved u = saved s := funext fun i => Function.update_of_ne (apart i 0) ..
  let t : State := ⟨((((u.put (port 0) (.ptr z.addr)).put (slot (arg 3)) w).put
    (slot (cell 31)) (.ptr z.addr)).put (slot (cell 32)) .nil).reg,
    s.heap.insert z.addr (siteRow z p (saved s (cell 31)))⟩
  have pos : u.reg (slot (arg 3)) = .ptr z.addr := (congrFun bank _).trans cur
  have old : u.reg (slot (cell 31)) = saved s (cell 31) := congrFun bank _
  have row : Function.update (siteRow z p w) 1 (saved s (cell 31)) =
      siteRow z p (saved s (cell 31)) := by funext i;fin_cases i <;> rfl
  have link : siteRow z p w .nil .nil .nil 1 = w := rfl
  have ev : pass.exec u = some t := by
    have lk : u.heap.lookup z.addr = some (siteRow z p w) := head
    simp +decide [pass,Fusion.retain,Step.seqList,Step.exec,pos,Store.put,lk,link,
      slots_ne (by decide : (cell 31).val ≠ (arg 3).val),old,row,t]
    rfl
  have keep (i) (a : i ≠ arg 3) (b : i ≠ cell 31) (c : i ≠ cell 32) :
      saved t i = saved s i := by
    simp only [reg_saved,t,Store.put,Function.update_of_ne (slots_ne (fun e => c (Fin.ext e))),
      Function.update_of_ne (slots_ne (fun e => b (Fin.ext e))),
      Function.update_of_ne (slots_ne (fun e => a (Fin.ext e))),Function.update_of_ne (apart _ _)]
    exact congrFun bank _
  have read : (rRead (slot (arg 3)) 7 (port 0)).Runs s u 1 s.size :=
    rRead_runs s (slot (arg 3)) 7 (port 0) cur head
  have eq : u.reg (port 0) = u.reg (slot (arg 9)) := by
    rw [←reg_saved,bank,zero];simp [u,Store.put]
  have run : (pass.toRoutine (port 27)).Runs u t 9 s.size := (Step.sound _ _ ev).1
  refine ⟨t,(Routine.seq_runs (port 27) read
    (ifEq_true (Q:=Second.Direction.body) eq run)).mono (by decide)
      (max_le le_rfl (max_le le_rfl le_rfl)),rfl,?_,?_,
      (keep _ (by decide) (by decide) (by decide)).trans zero,
      keep _ (by decide) (by decide) (by decide),?_,?_⟩
  · simp (disch := apply slots_ne;decide) only
      [reg_saved,t,Store.put,Function.update_of_ne,Function.update_self]
  · simp (disch := apply slots_ne;decide) only
      [reg_saved,t,Store.put,Function.update_of_ne,Function.update_self]
  · rintro i (rfl|rfl|rfl) <;> exact keep _ (by decide) (by decide) (by decide)
  simp [bit,reg_saved,t,Store.put]

theorem reverse {g : Heap} {v : Word} {out : Option (EdgeEquality S T H × EdgeEquality S T H × BandJob)}
    (rows : ReverseBatch h v bs g w out) (hp : Split s.heap h d)
    (cur : saved s (arg 3) = v) (zero : saved s (arg 9) = .nil)
    (tape : Second.Pinned.Tape base x side τ d (saved s (cell 25)) old) :
    v ≠ .nil ∧ ∃ a, round.Runs s a (384*bs.length+11) s.size ∧
      a.heap = packedHeap (g ∪ d) w (saved s (cell 25)) (jobOf out) ∧
      saved a (arg 3) = w ∧ saved a (cell 25) = packedHead (saved s (cell 25)) (jobOf out) ∧
      saved a (arg 9) = .nil ∧ saved a (cell 31) = saved s (cell 31) ∧
      Keeps s a ∧ bit a = if out.isSome then true else bit s := by
  have head : ∃ i row, v = .ptr i ∧ h.lookup i = some row := by
    cases rows with
    | cuts part cuts => exact ⟨_,_,rfl,part.read cuts.head⟩
    | orphan part data => exact ⟨_,_,rfl,part.read (TieBookWrapper.rightRead data.off (Finmap.lookup_insert _))⟩
    | whole => exact ⟨_,_,rfl,Finmap.lookup_insert _⟩
    | join more | flush more => cases more;exact ⟨_,_,rfl,Finmap.lookup_insert _⟩
  obtain ⟨i,row,rfl,lk⟩ := head
  let u := s.put (port 0) (row 7)
  have bank : saved u = saved s := funext fun i => Function.update_of_ne (apart i 0) ..
  have neq : u.reg (port 0) ≠ u.reg (slot (arg 9)) := by
    rw [←reg_saved,bank,zero]
    intro eq
    exact rows.bounds.2.2.1 (.inr ⟨i,row,rfl,lk,by simpa [u,Store.put] using eq⟩)
  have read := rRead_runs s (slot (arg 3)) 7 (port 0) cur (hp.read lk)
  obtain ⟨live,a,one,eq,ptr,head,nil,held,kept,flag⟩ :=
    Second.Direction.batch (s:=u) rows hp ((congrFun bank _).trans cur)
      ((congrFun bank _).trans zero) (by rw [bank];exact tape)
  rw [bank] at eq head held
  have fixed : Keeps s u := fun i _ => congrFun bank i
  refine ⟨live,a,(Routine.seq_runs (port 27) read
    (ifEq_false (P:=pass.toRoutine (port 27)) neq one)).mono (by omega)
    (max_le le_rfl (max_le le_rfl le_rfl)),eq,ptr,head,nil,held,fixed.trans kept,?_⟩
  rw [flag,bit,bank];rfl

end DCH.Unified.Merger.PhysMergerFinal.Start.Reverse
