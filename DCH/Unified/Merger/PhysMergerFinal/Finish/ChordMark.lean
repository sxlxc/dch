module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutReplay
public import DCH.Unified.Merger.DisjointCoreCreate.CutEmit
import Mathlib.Tactic

/-! Mark the open interval between the two supplied chord endpoints.
The loop costs five steps per newly hidden vertex. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}


def next_ (vs : List Loc) (r : Loc) := front ((vs ++ [r]).map Loc.addr)

def Path (h : Heap) (r : Loc) : List Loc → Prop
  | [] => True
  | v::vs =>
    (∃ a, h.lookup v.addr = some a ∧ a 1 = next_ vs r) ∧
      v.addr ≠ r.addr ∧ Path h r vs

def label (h : Heap) (i : ℕ) : List Loc → Heap
  | [] => h
  | v::vs => label (updField h (some v.addr) 7 (.ptr i)) i vs

@[simp] theorem label_keys : (label h i vs).keys = h.keys := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih => rw [label,ih,updField_keys]

theorem label_lookup :
    (label h i vs).lookup j = (h.lookup j).map
      (fun row => if j ∈ vs.map Loc.addr then Function.update row 7 (.ptr i) else row) := by
  induction vs generalizing h with
  | nil => simp [label]
  | cons v vs ih =>
    rw [label,ih]
    by_cases e : j = v.addr
    · subst j
      cases x : h.lookup v.addr <;>
        simp [updField,x,Finmap.lookup_insert,Function.update_idem]
    rw [updField_lookup_ne _ _ (by simpa using Ne.symm e)]
    simp [e]

theorem Path.poke (p : Path h r vs) {a : ℕ} {k : Fin 10} {w : Word} (ne : k ≠ 1) :
    Path (updField h (some a) k w) r vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨⟨_,rd,eq⟩,n,t⟩ := p
    obtain ⟨_,lk,u⟩ := SpineFront.read_update rd (some a) k w
    exact ⟨⟨_,lk,by simp [u,ne.symm,eq]⟩,n,ih t⟩

theorem Path.label_split (p : Path h r vs) (sp : Split g h f) :
    Split (label g i vs) (label h i vs) f := by
  induction vs generalizing h g with
  | nil => exact sp
  | cons v vs ih =>
    obtain ⟨⟨_,rd,_⟩,_,tail⟩ := p
    exact ih (tail.poke (by decide : (7 : Fin 10) ≠ 1)) (sp.poke
      (fun _ e => Option.some.inj e ▸ Finmap.mem_of_lookup_eq_some rd) 7 (.ptr i))

def markStep : Micro := .seqList [.write 0 7 9,.read 0 1 0]
def mark : Code := repeatWhileNeq 0 1 8 (markStep.toRoutine 8)

theorem mark_runs (path : Path h r vs) (sp : Split s.heap h f)
    (cur : s.reg 0 = next_ vs r) (stop : s.reg 1 = .ptr r.addr) (cut : s.reg 9 = .ptr i) :
    ∃ t, mark.Runs s t (5*vs.length+1) s.size ∧ Split t.heap (label h i vs) f ∧
      t.reg 0 = .ptr r.addr ∧ ∀ j : Fin 16, j ≠ 0 → t.reg j = s.reg j := by
  induction vs generalizing s h with
  | nil => exact ⟨s,whileNeq_done (cur.trans stop.symm),sp,cur,fun _ _ => rfl⟩
  | cons v vs ih =>
    obtain ⟨⟨row,rd,eq⟩,off,tail⟩ := path
    change s.reg 0 = .ptr v.addr at cur
    let u : Mem := ⟨(s.put 0 (row 1)).reg,updField s.heap (some v.addr) 7 (.ptr i)⟩
    have ev : markStep.exec s = some u := by
      simp +decide [markStep,Step.seqList,Step.exec,u,updField,cur,cut,sp.read rd,Store.put]
    have go : (markStep.toRoutine 8).Runs s u 3 s.size := (Step.sound _ 8 ev).1
    have keep (j : Fin 16) (n : j ≠ 0) : u.reg j = s.reg j := by simp [u,Store.put,n]
    have part : Split u.heap (updField h (some v.addr) 7 (.ptr i)) f :=
      sp.poke (n:=some v.addr) (by rintro _ ⟨⟩;exact Finmap.mem_of_lookup_eq_some rd) 7 (.ptr i)
    obtain ⟨t,run,out,done,fixed⟩ := ih (s:=u) (tail.poke (by decide)) part eq
      ((keep _ (by decide)).trans stop) ((keep _ (by decide)).trans cut)
    have ne : s.reg 0 ≠ s.reg 1 := by simp [cur,stop,off]
    exact ⟨_,(whileNeq_step ne go run).mono (by simp;omega) (by simp [u,Store.size]),out,done,
      fun j n => (fixed _ n).trans (keep _ n)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Chord
