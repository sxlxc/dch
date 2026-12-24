module

public import DCH.Hull.ChartEpochTicketArenaGuide
import Mathlib.Tactic

/-! A continuation stack for walking every physical dictionary row. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.ArenaChart.Roster
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open scoped Classical

variable {h k : Rows 6} {n m i : ℕ} {p : Point} {w : Word} {ps qs ys : List Point}

inductive Later (h : Rows 6) : Word → List Point → ℕ → Prop where
  | nil : Later h .nil [] 0
  | cons {i : ℕ} {v : Row} {xs ys : List Point} {n m : ℕ}
      (read : h.lookup i=some v) (item : Guide h (v 0) xs n) (tail : Later h (v 1) ys m) :
      Later h (.ptr i) (ys++xs) (m+2*n+1)

theorem Later.more (old : Later h w ps n) (kept : Includes h k) : Later k w ps n := by
  induction old with
  | nil => exact .nil
  | cons rd val _ ih => exact .cons (kept.get rd) (val.more kept) ih

theorem appendable (old : Entries h w ps) (kept : Includes h k) : Entries k w ps := by
  induction ps generalizing w with
  | nil => exact old
  | cons a xs ih =>
    obtain ⟨i,row,eq,rd,x,y,tail⟩ := old
    exact ⟨i,row,eq,kept.get rd,x,y,ih tail⟩

abbrev Mem := Store 12 6
abbrev Code := Routine 12 6
abbrev Steps := Script 12 6
variable {s t : Mem} {u : Word}

def pack (a b c dest : Fin 12) : Steps :=
  ops [.write 11 0 a,.write 11 1 b,.write 11 2 c,.assignment (.copy 11 dest)]

def push (a b c dest : Fin 12) : Code :=
  .seq 0 (Arena.blankPtr (R:=8) (F:=4) 11) ((pack a b c dest).code 0)

def rowOf (a b c : Word) : Row := ![a,b,c,.nil,.nil,.nil]

def fresh (s : Mem) := s.heap.keys.sup Nat.succ

def added (s : Mem) (a b c dest : Fin 12) : Mem :=
  let i := fresh s
  let r := rowOf (s.reg a) (s.reg b) (s.reg c)
  ⟨Function.update (Function.update s.reg 11 (.ptr i)) dest (.ptr i),s.heap.insert i r⟩

theorem preserves (s : Mem) (a b c dest : Fin 12) : Includes s.heap (added s a b c dest).heap := by
  intro i hi
  have ne : i≠fresh s := fun e => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ)
    (show fresh s∈s.heap.keys from e ▸ hi))
  exact Finmap.lookup_insert_of_ne _ ne

theorem push_runs (s : Mem) (a b c dest : Fin 12) (x : a≠11) (y : b≠11) (z : c≠11) :
    (push a b c dest).Runs s (added s a b c dest) 10 (s.size+1) := by
  let start : Mem := ⟨Function.update s.reg 11 (.ptr (fresh s)),s.heap.insert (fresh s) (fun _ => .nil)⟩
  have alloc : (Arena.blankPtr (R:=8) (F:=4) 11).Runs s start 1 (s.size+1) :=
    Arena.blankPtr_runs (R:=8) (F:=4) s 11
  have same : Function.update (Function.update (Function.update (fun _ : Fin 6 => Word.nil)
      0 (s.reg a)) 1 (s.reg b)) 2 (s.reg c)=rowOf (s.reg a) (s.reg b) (s.reg c) := by
    funext j;fin_cases j <;> rfl
  have fill : (pack a b c dest).exec start=some (added s a b c dest) := by
    simp [pack,ops,Script.exec,Atom.exec,Assignment.eval,start,Store.put,added,
      Function.update_of_ne,x,y,z,same]
  exact (Routine.seq_runs 0 alloc ((pack a b c dest).sound _ fill).1).mono le_rfl
    (max_le le_rfl alloc.output_size)

end DCH.Primal.Physical.ChartIndex.Growth.ArenaChart.Roster
