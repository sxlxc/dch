module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DCH.Unified.JoinDelete (updField updField_lookup_ne updField_lookup_self)
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step repeatWhileNeq whileNeq_done whileNeq_step)
open scoped Classical

/-- The two cursor fields change in each header of the worklist.
All other fields, including the successor, survive the pass. -/
structure Stamped (h g : Heap) (ids : List ℕ) (l r : Word) : Prop where
  keys : g.keys = h.keys
  away : ∀ i ∉ ids, g.lookup i = h.lookup i
  rows : ∀ i ∈ ids, ∃ row, h.lookup i = some row ∧
    g.lookup i = some (Function.update (Function.update row 7 l) 8 r)

variable {s : Store 6 10} {h g : Heap} {ids : List ℕ} {zs : List SiteData}
  {l r : Word}

theorem Stamped.fields (log : Stamped h g ids l r) (i : ℕ) (mem : i ∈ ids) :
    field g i 7 = l ∧ field g i 8 = r := by
  obtain ⟨_,_,read⟩ := log.rows i mem
  simp +decide [field,read]

theorem Stamped.lookup (log : Stamped h g ids l r) (i : ℕ) (mem : i ∈ ids)
    {row : Row} (rd : h.lookup i = some row) :
    g.lookup i = some (Function.update (Function.update row 7 l) 8 r) := by
  obtain ⟨_,before,after⟩ := log.rows i mem
  obtain rfl := Option.some.inj (before.symm.trans rd)
  exact after

theorem Stamped.worklist (log : Stamped h g (zs.map SiteData.addr) l r)
    (work : Worklist h zs) : Worklist g zs := by
  have fixed (u : BoundRec) (v : Word) (read : h.lookup u.addr = some (boundRow u v)) :
      g.lookup u.addr = some (boundRow u v) := by
    refine (log.away _ ?_).trans read
    intro hit
    obtain ⟨z,mz,eq⟩ := List.mem_map.mp hit
    obtain ⟨_,_,_,_,_,_,_,head,_⟩ := work_available work z mz
    rw [eq,read] at head
    have diff := congrFun (Option.some.inj head) 6
    change Word.nil = Word.scalar _ at diff
    contradiction
  suffices ∀ xs : List SiteData, xs ⊆ zs → Worklist h xs → Worklist g xs from
    this zs (by exact fun _ m => m) work
  intro xs
  induction xs with
  | nil => exact fun _ _ => trivial
  | cons z xs ih =>
    intro sub pre
    obtain ⟨⟨p,q,_,_,a,b,rd,lo,hi⟩,tail⟩ := pre
    refine ⟨⟨p,q,l,r,a,b,?_,fixed _ _ lo,fixed _ _ hi⟩,ih (fun _ m => sub (.tail _ m)) tail⟩
    refine (log.lookup z.addr (List.mem_map_of_mem (sub List.mem_cons_self)) rd).trans ?_
    congr 1
    funext j
    fin_cases j <;> rfl

namespace Stamp

/-- Keep the two supplied locators in registers 1 and 2 during the walk. -/
def write : Step 6 10 := .seqList [.write 0 7 1,.write 0 8 2,.read 0 9 0]

def loop : Routine 6 10 := repeatWhileNeq 0 3 5 (write.toRoutine 5)

theorem loop_runs (head : s.reg 0 = front ids) (left : s.reg 1 = l)
    (right : s.reg 2 = r) (zero : s.reg 3 = .nil)
    (walk : ArchivePath.Walk s.heap 9 ids) (nd : ids.Nodup) :
    ∃ t, loop.Runs s t (7 * ids.length + 1) s.size ∧ Stamped s.heap t.heap ids l r := by
  induction ids generalizing s with
  | nil =>
    refine ⟨s,?_,rfl,fun _ _ => rfl,by simp⟩
    exact whileNeq_done (head.trans zero.symm)
  | cons i ids ih =>
    obtain ⟨⟨q,rd,next⟩,tail⟩ := walk
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp nd
    change s.reg 0 = .ptr i at head
    let H := updField (updField s.heap (some i) 7 l) (some i) 8 r
    let u : Store 6 10 := ⟨(s.put 0 (front ids)).reg,H⟩
    have ev : write.exec s = some u := by
      simp +decide [write,Step.seqList,Step.exec,head,left,right,rd,next,u,H,updField,Store.put]
    have go : (write.toRoutine 5).Runs s u 5 s.size := (Step.sound _ _ ev).1
    have keep : ArchivePath.Walk u.heap 9 ids :=
      (tail.update (p:=some i) (k:=7) l (.inl (by decide))).update (p:=some i) (k:=8) r
        (.inl (by decide))
    obtain ⟨t,run,log⟩ := ih (s:=u) rfl (by simp +decide [u,Store.put,left])
      (by simp +decide [u,Store.put,right]) (by simp +decide [u,Store.put,zero]) keep uniq
    have ne : s.reg 0 ≠ s.reg 3 := by simp [head,zero]
    have off (j : ℕ) (neq : j ≠ i) : u.heap.lookup j = s.heap.lookup j :=
      (updField_lookup_ne _ _ (mt Option.some.inj neq.symm)).trans
        (updField_lookup_ne _ _ (mt Option.some.inj neq.symm))
    refine ⟨t,(whileNeq_step ne go run).mono (by simp;omega)
      (max_le (max_le le_rfl le_rfl) (max_le go.output_size go.output_size)),?_,?_,?_⟩
    · rw [log.keys]
      simp [u,H]
    · intro j m
      simp only [List.mem_cons,not_or] at m
      exact (log.away _ m.2).trans (off j m.1)
    intro j mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨_,rd,(log.away _ fresh).trans
        (updField_lookup_self 8 r (updField_lookup_self 7 l rd))⟩
    obtain ⟨_,read,out⟩ := log.rows j old
    exact ⟨_,(off j (fun eq => fresh (eq ▸ old))).symm.trans read,out⟩

theorem path (work : Worklist h zs) : ArchivePath.Walk h 9 (zs.map SiteData.addr) := by
  induction zs with
  | nil => trivial
  | cons _ _ ih =>
    obtain ⟨⟨_,_,_,_,_,_,head,_⟩,tail⟩ := work
    exact ⟨⟨_,head,rfl⟩,ih tail⟩

end Stamp

def stamp : Routine 6 10 := .seq 5 ((Step.clear 3).toRoutine 5) Stamp.loop

theorem stamp_runs (head : s.reg 0 = front (zs.map SiteData.addr)) (left : s.reg 1 = l)
    (right : s.reg 2 = r) (work : Worklist s.heap zs)
    (nd : (zs.map SiteData.addr).Nodup) (small : zs.length ≤ 24) :
    ∃ t, stamp.Runs s t 171 s.size ∧ Stamped s.heap t.heap (zs.map SiteData.addr) l r ∧
      Worklist t.heap zs := by
  let u := s.put 3 .nil
  have init : ((Step.clear 3).toRoutine 5).Runs s u 1 s.size := (Step.sound _ _ rfl).1
  obtain ⟨t,run,log⟩ := Stamp.loop_runs (s:=u) (l:=l) (r:=r)
    (by simp +decide [u,Store.put,head]) (by simp +decide [u,Store.put,left])
    (by simp +decide [u,Store.put,right]) rfl (Stamp.path work) nd
  exact ⟨t,(Routine.seq_runs 5 init run).mono (by rw [List.length_map];omega)
    (max_le le_rfl le_rfl),log,log.worklist work⟩

end DCH.Unified.Merger.TwoPhaseEngine
