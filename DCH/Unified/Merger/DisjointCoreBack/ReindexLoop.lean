module
public import DCH.Unified.Merger.DisjointCoreBack.ReindexEnd
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.Reindex
open PointerMachine HeapFrame DCH.Unified.JoinDelete DCH.Merger
open TieBookWrapper (Heap Row Split Mem Micro)
open FingerTree24Mut (Step)
open scoped Classical

open DisjointCore DisjointCoreCreate.Archive
open DisjointCoreCreate.Incident (Read)
variable {s : Mem} {h g : Heap} {z : SiteData} {high : Bool} {i j a : ℕ}


def visit : Micro := .seqList [endpoint false,endpoint true,.read 0 1 0]
def loop := repeatWhileNeq 0 8 8 (visit.toRoutine 8)
def scan := Routine.seq 8 (rCopy 0 15) (.seq 8 loop
  ((.seq (.copy 15 0) (.clear 1) : Micro).toRoutine 8))

inductive Path : Heap → List SiteData → List Update → Prop
  | nil (h : Heap) : Path h [] []
  | cons {h : Heap} {z : SiteData} {ss : List SiteData} {lo hi us : List Update} : Writes h z false lo →
    Writes (apply h lo) z true hi → Read (apply (apply h lo) hi) z.addr 1 (top ss) →
    Path (apply (apply h lo) hi) ss us → Path h (z::ss) (lo ++ hi ++ us)

variable {us lo hi : List Update} {ss : List SiteData}

theorem visit_runs (l : Writes s.heap z false lo) (r : Writes (apply s.heap lo) z true hi)
    (next_ : Read (apply (apply s.heap lo) hi) z.addr 1 (top ss))
    (cur : s.reg 0 = .ptr z.addr) (nil : s.reg 8 = .nil) :
    ∃ t, (visit.toRoutine 8).Runs s t 140 s.size ∧ t.heap = apply (apply s.heap lo) hi ∧
      t.reg 0 = top ss ∧ t.reg 8 = .nil ∧ t.reg 15 = s.reg 15 := by
  obtain ⟨y,one,hp,k⟩ := end_exec l cur nil
  rw [← hp] at r next_
  obtain ⟨w,two,hq,j⟩ := end_exec r (k.1.trans cur) (k.2.1.trans nil)
  rw [← hq] at next_
  obtain ⟨_,rd,e⟩ := next_
  have keep := k.trans j
  have ev : visit.exec s = some (w.put 0 (top ss)) := by
    simp [visit,Step.seqList,Step.exec,one,two,keep.1.trans cur,rd,e]
  exact ⟨_,(Step.sound _ _ ev).1.mono (by decide) le_rfl,by rw [← hp];exact hq,rfl,
    keep.2.1.trans nil,keep.2.2⟩

theorem loop_runs (a : Path s.heap ss us) (cur : s.reg 0 = top ss) (nil : s.reg 8 = .nil) :
    ∃ t, loop.Runs s t (142*ss.length+1) s.size ∧ t.heap = apply s.heap us ∧
      t.reg 15 = s.reg 15 := by
  induction ss generalizing s us with
  | nil =>
    cases a
    exact ⟨_,whileNeq_done (cur.trans nil.symm),rfl,rfl⟩
  | cons z ss ih =>
    cases a with
    | cons l r n p =>
      obtain ⟨y,go,hp,hd,k,save⟩ := visit_runs l r n cur nil
      rw [← hp] at p
      obtain ⟨t,run,hq,kept⟩ := ih p hd k
      have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,top,firstId,optPtr,nil]
      have sz := go.output_size
      exact ⟨_,(whileNeq_step ne go run).mono (by simp;omega) (by omega),
        by simp only [hq,hp,apply,List.foldl_append],kept.trans save⟩

theorem scan_runs (a : Path s.heap ss us) (cur : s.reg 0 = top ss) (nil : s.reg 8 = .nil) :
    ∃ t, scan.Runs s t (142*ss.length+8) s.size ∧ t.heap = apply s.heap us ∧
      t.reg 0 = top ss ∧ t.reg 1 = .nil := by
  let y := s.put 15 (s.reg 0)
  have first : (rCopy 0 15).Runs s y 1 s.size := rCopy_runs s 0 15
  obtain ⟨u,go,hp,k⟩ := loop_runs (s:=y) a cur nil
  let t := (u.put 0 (u.reg 15)).put 1 .nil
  have last : ((.seq (.copy 15 0) (.clear 1) : Micro).toRoutine 8).Runs u t 3 u.size :=
    (Step.sound _ _ rfl).1
  have sz : u.size ≤ s.size := go.output_size
  exact ⟨t,(Routine.seq_runs 8 first (Routine.seq_runs 8 go last)).mono (by omega)
    (max_le le_rfl (max_le le_rfl sz)),hp,(show t.reg 0 = u.reg 15 from rfl).trans
      (k.trans cur),rfl⟩

end DCH.Unified.Merger.DisjointCoreBack.Reindex
