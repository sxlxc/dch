module
public import DCH.Unified.Merger.DisjointCoreBack.AnchorWrites
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack.Anchor
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate Archive
open Incident (Ready Tour Read start load loaded choose load_runs select_runs Keep)
open TieBookWrapper (Mem Heap Row Micro)
open FingerTree24Mut (Step)
open scoped Classical

variable {x : Data} {b : Bool} {f h g k : Heap} {z : SiteData}
  {ss : List SiteData} {s t : Mem} {ws : List (ℕ × ℕ)} {p q v : Loc}
  {vs xs ys : List Loc} {i a : ℕ} {w u : Word}


def mark (n : Fin 16) : Micro := .seq (.read n 2 10) (.write 10 7 0)
def marked (s : Mem) (v : Loc) (i : ℕ) : Mem :=
  ⟨(s.put 10 (.ptr v.cache)).reg,stamp s.heap v.cache i⟩

theorem mark_runs (n : Fin 16) (link : Linked s.heap v) (cur : s.reg n = .ptr v.addr)
    (site : s.reg 0 = .ptr i) : ((mark n).toRoutine 8).Runs s (marked s v i) 3 s.size := by
  obtain ⟨⟨r,lk,cache⟩,m⟩ := link
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp m
  have ev : (mark n).exec s = some (marked s v i) := by
    simp +decide [mark,Step.exec,Store.put,cur,lk,cache,marked,stamp,updField,site,rd]
  exact (Step.sound _ _ ev).1

def step : Micro := .seq (mark 7) (.read 7 1 7)
def loop := repeatWhileNeq 7 4 8 (step.toRoutine 8)

theorem tour_runs (go : Tour s.heap a w vs) (links : ∀ u ∈ vs, Linked s.heap u)
    (site : s.reg 0 = .ptr i) (cur : s.reg 7 = w) (stop : s.reg 4 = .ptr a) :
    ∃ t, loop.Runs s t (7*vs.length+1) s.size ∧
      t.heap = applyAll s.heap (list i vs) ∧ Keep s t := by
  induction vs generalizing s w with
  | nil =>
    cases go
    exact ⟨_,whileNeq_done (cur.trans stop.symm),rfl,rfl,rfl,rfl⟩
  | cons v vs ih =>
    cases go with
    | @step _ _ y rd ne tail =>
      let z := marked s v i
      have first := mark_runs 7 (links v List.mem_cons_self) cur site
      have e : Same s.heap z.heap := same _ _ _
      obtain ⟨_,lk,eq⟩ := read rd e (by decide)
      have key : z.reg 7 = .ptr v.addr := cur
      have ev : (Step.read 7 1 7).exec z = some (z.put 7 y) := by simp [Step.exec,key,lk,eq]
      have run : (step.toRoutine 8).Runs s (z.put 7 y) 5 s.size :=
        (Routine.seq_runs 8 first (Step.sound _ _ ev).1).mono le_rfl (max_le le_rfl first.output_size)
      obtain ⟨u,rest,hp,k⟩ := ih (s:=z.put 7 y) (tour tail e)
        (fun w m => (links _ (.tail _ m)).move e) site rfl stop
      have neq : s.reg 7 ≠ s.reg 4 := by simp [cur,stop,ne]
      have sz := run.output_size
      exact ⟨_,(whileNeq_step neq run rest).mono (by simp;omega) (by omega),hp,k.1,k.2⟩

def visit : TieBookWrapper.Code := .seq 8 (load.toRoutine 8) (.seq 8 (choose.toRoutine 8)
  (.seq 8 ((mark 3).toRoutine 8) (.seq 8 ((mark 4).toRoutine 8)
    (.seq 8 loop ((.copy 2 0 : Micro).toRoutine 8)))))

theorem visit_runs (a : Ready s.heap z u)
    (links : ∀ v ∈ z.lo.vertex :: z.hi.vertex :: z.inner.dropLast, Linked s.heap v)
    (cur : s.reg 0 = .ptr z.addr) (nil : s.reg 1 = .nil) :
    ∃ t, visit.Runs s t (7*z.inner.length+29) s.size ∧
      t.heap = applyAll s.heap (touch z) ∧ t.reg 0 = u ∧ t.reg 1 = .nil := by
  obtain ⟨w,rd,go⟩ := a.route
  let y := (loaded s z u w).put 7 (start z w)
  let b := marked y z.lo.vertex z.addr
  let t := marked b z.hi.vertex z.addr
  have one := load_runs a cur rd
  have two := select_runs nil z u w
  have three := mark_runs (s:=y) 3 (links _ List.mem_cons_self) rfl cur
  have mid : Same s.heap b.heap := same _ _ _
  have more := mark_runs (s:=b) 4 ((links _ (.tail _ List.mem_cons_self)).move mid) rfl cur
  have sub : Same s.heap t.heap := mid.trans (same _ _ _)
  have start_ : t.reg 7 = start z w := rfl
  obtain ⟨v,four,hp,keep⟩ := tour_runs (tour go sub)
    (fun v n => (links _ (.tail _ (.tail _ n))).move sub) cur start_ rfl
  have five : ((.copy 2 0 : Micro).toRoutine 8).Runs v (v.put 0 (v.reg 2)) 1 v.size :=
    (Step.sound _ _ rfl).1
  have sb : b.size ≤ s.size := three.output_size
  have sz : t.size ≤ b.size := more.output_size
  have vs := four.output_size
  have n := List.length_dropLast (xs:=z.inner)
  exact ⟨_,(Routine.seq_runs _ one (Routine.seq_runs _ two (Routine.seq_runs _ three
    (Routine.seq_runs _ more (Routine.seq_runs _ four five))))).mono (by omega) (by
      change max s.size (max s.size (max s.size (max b.size (max t.size v.size)))) ≤ s.size
      omega),hp,(show (v.put 0 (v.reg 2)).reg 0 = v.reg 2 from rfl).trans keep.2.2,keep.2.1.trans nil⟩

def fullScan := repeatWhileNeq 0 1 8 visit

theorem fullScan_runs (a : Path s.heap ss) (cur : s.reg 0 = top ss) (nil : s.reg 1 = .nil) :
    ∃ t, fullScan.Runs s t (31*slots ss+1) s.size ∧ t.heap = applyAll s.heap (fullBatch ss) := by
  induction ss generalizing s with
  | nil => exact ⟨_,whileNeq_done (cur.trans nil.symm),rfl⟩
  | cons z ss ih =>
    obtain ⟨y,one,hp,next_,eq⟩ := visit_runs a.1.1 a.1.2 cur nil
    obtain ⟨t,two,out⟩ := ih (s:=y) (by rw [hp];exact a.2.move (preserve _ _)) next_ eq
    have live : s.reg 0 ≠ s.reg 1 := by simp [cur,nil,top,firstId,optPtr]
    have sz := one.output_size
    exact ⟨_,(whileNeq_step live one two).mono (by simp [slots];omega) (by omega),
      by simp only [out,hp,fullBatch,List.flatMap_cons,append]⟩

/-- The contact and hit indices are installed by `Reindex.scan`.
No payload walks remain in the spine binder. -/
def scan := (.skip : Micro).toRoutine 8

theorem scan_runs (s : Mem) (ss : List SiteData) :
    scan.Runs s s 0 s.size ∧ s.heap = applyAll s.heap (batch ss) :=
  ⟨(Step.sound (.skip : Micro) 8 (show (Step.skip : Micro).exec s = some s from rfl)).1,rfl⟩

end DCH.Unified.Merger.DisjointCoreBack.Anchor
