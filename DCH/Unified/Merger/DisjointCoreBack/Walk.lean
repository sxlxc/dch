module
public import DCH.Unified.Merger.DisjointCoreBack.Hull
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row Mem Micro Split)
open FingerTree24Mut (Step)
open MergerBands
open scoped Classical

namespace Hull
def hop (r : Fin 16) : Micro := .seqList [.write 0 9 r,.write r 8 0,.copy r 0]
def step : TieBookWrapper.Code := .seq 8 (rRead 0 1 4) ((hop 4).toRoutine 8)
def walk := repeatWhileNeq 0 5 8 step

variable {s : Mem} {h f : Heap} {i k : ℕ} {es : List Edge} {x : Data}

theorem hop_runs (sp : Split s.heap h f) (p : PointAt x h i) (q : PointAt x h k)
    (cur : s.reg 0 = .ptr i) {r : Fin 16} (dst : s.reg r = .ptr k) :
    ∃ t, ((hop r).toRoutine 8).Runs s t 5 s.size ∧ Split t.heap (stitch h (i,k)) f ∧
      t.reg 0 = .ptr k ∧ ∀ j, j ≠ 0 → t.reg j = s.reg j := by
  let g := updField s.heap (some i) 9 (.ptr k)
  let t : Mem := ⟨(s.put 0 (.ptr k)).reg,updField g (some k) 8 (.ptr i)⟩
  have one := sp.poke (n:=some i) (by rintro _ ⟨⟩;exact Finmap.mem_keys.mp p.1) 9 (.ptr k)
  have two := one.poke (n:=some k) (by
    rintro _ ⟨⟩;rw [← Finmap.mem_keys,updField_keys];exact q.1) 8 (.ptr i)
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp p.1)
  obtain ⟨_,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (show k ∈
    (updField h (some i) 9 (.ptr k)).keys by rw [updField_keys];exact q.1))
  have read := one.read lk
  have ev : (hop r).exec s = some t := by
    simp only [hop,Step.seqList,Step.exec,t,g,cur,dst,sp.read rd,updField] at read ⊢
    simp [read,dst,cur,Store.put]
  exact ⟨t,(Step.sound _ _ ev).1,two,rfl,fun _ n => Function.update_of_ne n ..⟩

def Kept (s t : Mem) := ∀ j : Fin 16, j ≠ 0 → j ≠ 4 → t.reg j = s.reg j

theorem walk_runs (path : Path x h i k es) (sp : Split s.heap h f)
    (cur : s.reg 0 = .ptr i) (stop : s.reg 5 = .ptr k) :
    ∃ t, walk.Runs s t (9*es.length+1) s.size ∧ Split t.heap (sew h es) f ∧
      t.reg 0 = .ptr k ∧ Kept s t := by
  induction es generalizing i h s with
  | nil =>
    cases path
    exact ⟨_,whileNeq_done (cur.trans stop.symm),sp,cur,fun _ _ _ => rfl⟩
  | cons e es ih =>
    cases path with
    | @next a b _ _ off ne rd tail =>
      obtain ⟨r,lk,n⟩ := rd
      have p := (Path.next off ne ⟨_,lk,n⟩ tail).first
      have one := rRead_runs s 0 1 4 cur (sp.read lk)
      rw [n] at one
      let y := s.put 4 (.ptr b)
      obtain ⟨u,go,part,top,keep⟩ := hop_runs (s:=y) (r:=4) sp p tail.first cur rfl
      have save : Kept s u := fun j nz nf => (keep _ nz).trans (Function.update_of_ne nf ..)
      obtain ⟨t,run,out,last,fixed⟩ := ih (tail.move (edge_frame p tail.first)) part top
        ((save 5 (by decide) (by decide)).trans stop)
      have diff : s.reg 0 ≠ s.reg 5 := by simp [cur,stop,ne]
      have sz : u.size ≤ s.size := go.output_size
      exact ⟨_,(whileNeq_step diff (Routine.seq_runs 8 one go) run).mono (by simp;omega)
        (by change max (max s.size (max s.size s.size)) (max u.size u.size) ≤ _;omega),out,last,
        fun j m n => (fixed j m n).trans (save j m n)⟩

end Hull

end DCH.Unified.Merger.DisjointCoreBack
