module
public import DCH.Unified.Merger.DisjointCoreBack.CutCopy
public import DCH.Unified.Merger.DisjointCoreBack.Endpoint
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

open DisjointCoreCreate Mark
namespace Slab

def advance : Micro := .seq (.copy 0 1) (.read 0 2 0)
def walk := repeatWhileNeq 0 8 8 (advance.toRoutine 8)
def tail (cs : List Cut) (o : Option ℕ) := (cs.map Cut.addr).getLast?.or o

variable {s : Mem} {cs : List Cut} {o : Option ℕ}
theorem walk_runs (rows : track s.heap cs) (cur : s.reg 0 = frontCut cs)
    (nil : s.reg 8 = .nil) (prev : s.reg 1 = optPtr o) (live : Live s.heap o) :
    ∃ t, walk.Runs s t (5*cs.length+1) s.size ∧ t.heap = s.heap ∧
      t.reg 1 = optPtr (tail cs o) ∧ Live s.heap (tail cs o) ∧
      ∀ i : Fin 16, 2 ≤ i.val → t.reg i = s.reg i := by
  induction cs generalizing s o with
  | nil => exact ⟨_,whileNeq_done (cur.trans nil.symm),rfl,prev,live,fun _ _ => rfl⟩
  | cons c cs ih =>
    obtain ⟨⟨r,rd,_,_,n⟩,rest⟩ := rows
    change s.reg 0 = .ptr c.addr at cur
    let y := (s.put 1 (.ptr c.addr)).put 0 (frontCut cs)
    have ev : advance.exec s = some y := by simp [advance,Step.exec,cur,rd,n,y,Store.put]
    have m : Live s.heap (some c.addr) := by
      rintro _ ⟨⟩;exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
    obtain ⟨t,go,hp,last,k,keep⟩ := ih (s:=y) rest rfl nil rfl m
    have eq : tail (c::cs) o = tail cs (some c.addr) := by
      cases cs with
      | nil => rfl
      | cons d ds =>
        simp [tail,List.getLast?_eq_some_getLast]
    have ne : s.reg 0 ≠ s.reg 8 := by simp [cur,nil]
    rw [eq]
    have one : (advance.toRoutine 8).Runs s y 3 s.size := (Step.sound _ _ ev).1
    refine ⟨_,(whileNeq_step ne one go).mono (by simp;omega) (by simp [y,Store.size,Store.put]),
      hp,last,k,?_⟩
    intro i hi
    rw [keep i hi];fin_cases i <;> first | rfl | contradiction

structure Hook where
  root : ℕ
  pre : Option ℕ
  post : Option ℕ

def Hook.regs (e : Hook) : Fin 16 → Word :=
  ![.nil,.nil,(optPtr e.post),optPtr e.pre,.ptr e.root,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil,.nil]

def Hook.forward (e : Hook) (j : Fin 10) (cs : List Cut) (h : Heap) :=
  let g := updField h (tail cs none) 2 (optPtr e.post)
  let head := if frontCut cs = .nil then (optPtr e.post) else frontCut cs
  match e.pre with
  | none => updField g (some e.root) j head
  | some i => updField g (some i) 2 head

def choose : Micro := .ifEq 0 8 (.copy 2 5) (.copy 0 5)
def connect (j : Fin 10) : Micro := .ifEq 3 8 (.write 4 j 5) (.write 3 2 5)
def forward (j : Fin 10) : TieBookWrapper.Code := .seq 8 (choose.toRoutine 8)
  (.seq 8 walk (.seq 8 (poke 1 2 2) ((connect j).toRoutine 8)))

theorem forward_runs {e : Hook} (j : Fin 10) {h : Heap} (rows : track h cs)
    (root : e.root ∈ h.keys) (pre : Live h e.pre) :
    ∃ t, (forward j).Runs ((⟨e.regs,h⟩ : Mem).put 0 (frontCut cs)) t (5*cs.length+10) h.keys.card ∧
      t.heap = e.forward j cs h ∧ t.reg 1 = optPtr (tail cs none) ∧
      t.reg 2 = optPtr e.post ∧ t.reg 3 = optPtr e.pre ∧ t.reg 8 = .nil ∧
      t.reg 5 = (if frontCut cs = .nil then optPtr e.post else frontCut cs) := by
  let s : Mem := (⟨e.regs,h⟩ : Mem).put 0 (frontCut cs)
  let head := if frontCut cs = .nil then (optPtr e.post) else frontCut cs
  let u := s.put 5 head
  have ev : choose.exec s = some u := by
    change (if frontCut cs = Word.nil then _ else _) = _
    unfold u head
    split <;> rfl
  have one : (choose.toRoutine 8).Runs s u 2 s.size := (Step.sound _ _ ev).1
  obtain ⟨v,go,hp,last,live,keep⟩ := walk_runs (s:=u) (o:=none) rows rfl rfl rfl (by simp [Live])
  have eq : v.heap = h := hp
  have two := poke_runs (s:=v) (dst:=2) (w:=(optPtr e.post)) 2 last (keep 8 (by decide))
    (keep 2 (by decide)) (by rw [hp];exact live)
  let g := updField h (tail cs none) 2 (optPtr e.post)
  let y : Mem := ⟨v.reg,g⟩
  have link : y.reg 3 = optPtr e.pre := keep 3 (by decide)
  have nil : y.reg 8 = .nil := keep 8 (by decide)
  have addr : y.reg 4 = .ptr e.root := keep 4 (by decide)
  have dst : y.reg 5 = head := keep 5 (by decide)
  have dom : g.keys = h.keys := updField_keys ..
  have done : (connect j).exec y = some ⟨y.reg,e.forward j cs h⟩ := by
    have same : y.heap = g := rfl
    cases m : e.pre with
    | none =>
      obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (dom.symm ▸ root))
      simp only [Hook.forward,m,show updField h (tail cs none) 2 (optPtr e.post) = g from rfl]
      simp [connect,Step.exec,link,m,nil,optPtr,addr,dst,same,head,updField,rd]
    | some i =>
      obtain ⟨r,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (dom.symm ▸ pre i m))
      simp only [Hook.forward,m,show updField h (tail cs none) 2 (optPtr e.post) = g from rfl]
      simp [connect,Step.exec,link,m,nil,optPtr,dst,same,head,updField,rd]
  rw [eq] at two
  have end_ : ((connect j).toRoutine 8).Runs y _ 2 y.size := (Step.sound _ _ done).1
  have vsz : v.size = h.keys.card := by rw [Store.size,eq]
  have ysz : y.size = h.keys.card := congrArg Finset.card dom
  exact ⟨_,(Routine.seq_runs 8 one (Routine.seq_runs 8 go (Routine.seq_runs 8 two end_))).mono
    (by omega) (by change max h.keys.card (max h.keys.card (max v.size y.size)) ≤ _;omega),
    rfl,last,keep 2 (by decide),link,nil,dst⟩

end Slab

end DCH.Unified.Merger.DisjointCoreBack
