module

public import DCH.Unified.Merger.GuardWindow.Cut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.GuardWindow
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter PhysMergerImpl MergerBands
open FingerTree24Mut (Step)
open scoped Classical

namespace Cut
open SymbolicApply

structure Boundary where
  addr : ℕ
  row : CertRefine.Row
  x : ℝ

def first (z : Word) (bs : List Boundary) := Arena.front (bs.map Boundary.addr) z

def Path (h : Rows 10) (z : Word) : List Boundary → Prop
  | [] => True
  | b::bs => h.lookup b.addr = some b.row ∧ b.row 5 = .scalar b.x ∧
    b.row 9 = first z bs ∧ Word.ptr b.addr ≠ z ∧ Path h z bs

def fill (b : Boundary) (xs : Entries) :=
  Function.update (Function.update b.row 6 (patchNextWord xs)) 7 (patchNextWord (rest b.x xs))

def populate (h : Rows 10) (xs : Entries) : List Boundary → Rows 10
  | [] => h
  | b::bs => populate (h.insert b.addr (fill b xs)) (rest b.x xs) bs

def remaining (xs : Entries) : List Boundary → Entries
  | [] => xs
  | b::bs => remaining (rest b.x xs) bs

def enter : Step 16 10 := .seqList [.copy 0 2,.read 1 5 4,.copy 1 6]
def leave : Step 16 10 := .seqList [.write 1 6 2,.write 1 7 0,.read 1 9 1]
def body : CertRefine.Program := .seq 8 (enter.toRoutine 8) (.seq 8 scan (leave.toRoutine 8))
def partition : CertRefine.Program := repeatWhileNeq 1 3 8 body

variable {s : Mem} {xs : Entries} {z : Word} {bs : List Boundary} {h : Rows 10}

theorem Path.change (path : Path h z bs) {i : ℕ} (ne : i ∉ bs.map Boundary.addr)
    (r : CertRefine.Row) : Path (h.insert i r) z bs := by
  induction bs with
  | nil => trivial
  | cons a bs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at ne
    exact ⟨(Finmap.lookup_insert_of_ne _ (Ne.symm ne.1)).trans path.1,path.2.1,path.2.2.1,
      path.2.2.2.1,ih path.2.2.2.2 ne.2⟩

theorem cut_runs {b : Boundary} (rows : PatchListRows h (patchNextWord xs) xs)
    (cur : s.reg 0 = patchNextWord xs) (nil : s.reg 8 = .nil)
    (addr : s.reg 1 = .ptr b.addr) (heap : s.heap = h)
    (lk : h.lookup b.addr = some b.row) (bound : b.row 5 = .scalar b.x) :
    ∃ t, body.Runs s t (7*width b.x xs+20) s.size ∧
      t.heap = h.insert b.addr (fill b xs) ∧ t.reg 0 = patchNextWord (rest b.x xs) ∧
      t.reg 1 = b.row 9 ∧ t.reg 3 = s.reg 3 ∧ t.reg 8 = .nil ∧
      PatchListRows h (patchNextWord (rest b.x xs)) (rest b.x xs) := by
  let u := ((s.put 2 (patchNextWord xs)).put 4 (.scalar b.x)).put 6 (.ptr b.addr)
  have ev : enter.exec s = some u := by
    simp +decide [enter,Step.seqList,Step.exec,u,Store.put,addr,cur,heap,lk,bound]
  obtain ⟨v,go,eq,out,tail,keep⟩ := scan_runs (s:=u) (xs:=xs) (x:=b.x)
    (by change PatchListRows s.heap _ _;rw [heap];exact rows)
    (by simp +decide [u,Store.put,cur]) (by simp +decide [u,Store.put])
    (by simp +decide [u,Store.put,nil]) (by simp +decide [u,Store.put,nil])
  have a : v.reg 1 = .ptr b.addr := by
    rw [keep 1 (by decide) (by decide) (by decide)];simp +decide [u,Store.put,addr]
  have c : v.reg 2 = patchNextWord xs := by
    rw [keep 2 (by decide) (by decide) (by decide)];simp +decide [u,Store.put]
  have vh : v.heap = h := eq.trans heap
  let t : Mem := ⟨(v.put 1 (b.row 9)).reg,h.insert b.addr (fill b xs)⟩
  have done : leave.exec v = some t := by
    simp +decide [leave,Step.seqList,Step.exec,t,Store.put,a,c,vh,lk,fill,out]
  have run := Routine.seq_runs 8 (Step.sound _ 8 ev).1 (Routine.seq_runs 8 go (Step.sound _ 8 done).1)
  refine ⟨t,run.mono (by change 5+1+(_+1+5) ≤ _;omega) ?_,rfl,
    by simp +decide [t,Store.put,out],by simp [t,Store.put],?_,?_,?_⟩
  · have vs : v.size = s.size := congrArg (fun f => f.keys.card) eq
    change max s.size (max s.size v.size) ≤ _
    simp [vs]
  · simp +decide [t,Store.put,keep 3 (by decide) (by decide) (by decide),u]
  · simp +decide [t,Store.put,keep 8 (by decide) (by decide) (by decide),u,nil]

  rw [out] at tail
  rw [← heap]; exact tail
end Cut

end DCH.Unified.Merger.GuardWindow
