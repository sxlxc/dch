module

public import DCH.Hull.ChartEpochTicketReserveTrace
public import DCH.Machine.StableFields
import Mathlib.Tactic

/-! Popping the inactive suffix is charged to the original pushes. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame Protection FingerTree.Code.Flow
open Arena (port Plain dataFields head prev null blankPtr project)
open scoped Classical

variable {R : ℕ} {h : Rows 6} {k : Rows 8} {z a b i : ℕ}


variable {s : State R} {t : Host R} {v : Row} {r : Data}



def floorRow (z : ℕ) : Row := Function.update (fun _ => .nil) 7 (.ptr z)
def entryState (t : Host R) : State R :=
  ⟨fun j => t.reg (port j),(project t.heap).insert (high t.heap) (fun _ => .nil)⟩
def initialized (t : Host R) : Host R :=
  let z := high t.heap
  let u := ((t.put (head R) (.ptr z)).put (prev R) .nil).put (null R) .nil
  {u with heap:=t.heap.insert z (floorRow z)}

def initRegs (R : ℕ) : Steps R :=
  Merger.Physical.BridgeCode.ops [.write (head R) 7 (head R),
    .assignment (.clear (prev R)),.assignment (.clear (null R))]
def setup (R : ℕ) : Op R := .seq (head R)
  (blankPtr (R:=R) (F:=6) (head R)) ((initRegs R).code (head R))

def call (P : Routine R 6) : Op R := .seq (head R) (setup R) (program P)

theorem entry_high (t : Host R) : high (entryState t).heap=high t.heap+1 := by
  rw [entryState]
  dsimp only
  rw [high_insert]
  exact max_eq_left (by simp [high])

theorem start_shape (t : Host R) :
    Shape (high t.heap) (high t.heap+1) (high t.heap+1) (entryState t).heap (initialized t).heap := by
  refine ⟨(entry_high _).le,Nat.lt_succ_self _,le_rfl,(high_insert ..).trans
    (max_eq_left (Nat.le_succ _)),?_,?_⟩
  · intro i r rd
    by_cases eq : i=high t.heap
    · subst i
      rw [entryState] at rd
      dsimp only at rd
      rw [Finmap.lookup_insert] at rd
      obtain rfl := Option.some.inj rd
      refine ⟨_,Finmap.lookup_insert _,?_⟩
      funext j;fin_cases j <;> rfl
    simp only [entryState,Finmap.lookup_insert_of_ne _ eq,Arena.project_lookup] at rd
    obtain ⟨x,rx,key⟩ := Option.map_eq_some_iff.mp rd
    exact ⟨x,(Finmap.lookup_insert_of_ne _ eq).trans rx,key⟩
  intro i l u
  have eq : i=high t.heap := by omega
  subst i
  exact ⟨floorRow _,Finmap.lookup_insert _,by simp [entryState,floorRow,marked],by simp [floorRow]⟩

theorem start (t : Host R) :
    (setup R).Runs t (initialized t) 8 (t.size+1) ∧
      View (high t.heap) (high (entryState t).heap) (high t.heap+1) (entryState t) (initialized t) := by
  let u : Host R := ⟨Function.update t.reg (head R) (.ptr (high t.heap)),
    t.heap.insert (high t.heap) (fun _ => .nil)⟩
  have alloc : (blankPtr (R:=R) (F:=6) (head R)).Runs t u 1 (t.size+1) :=
    Arena.blankPtr_runs (R:=R) (F:=6) t _
  have init : (initRegs R).exec u=some (initialized t) := by
    simp [initRegs,Merger.Physical.BridgeCode.ops,Merger.Physical.BridgeCode.Script.exec,
      Merger.Physical.BridgeCode.Atom.exec,Assignment.eval,Store.put,initialized,floorRow,u]
  rw [entry_high]
  refine ⟨(Routine.seq_runs _ alloc ((initRegs R).sound (head R) init).1).mono le_rfl
    (max_le le_rfl alloc.output_size),start_shape t,?_,?_,?_,Function.update_self ..⟩
  · exact fun j => (Function.update_of_ne (Arena.port_ne j 3) ..).trans
      ((Function.update_of_ne (Arena.port_ne j 1) ..).trans (Function.update_of_ne (Arena.port_ne j 0) ..))
  · simp [initialized,Store.put,head,prev,null]
  simp [initialized,Store.put,prev,null,nextFree]

theorem call_runs (P : Routine R 6) {D : Finset ℕ} {cost peak : ℕ}
    (ok : Guard D (entryState t)) (mark : high t.heap∈D)
    (go : P.Runs (entryState t) s cost peak) :
    ∃u b,(call P).Runs t u (38*cost+9) (t.size+1+cost) ∧
      View (high t.heap) (high s.heap) b s u := by
  obtain ⟨pre,init⟩ := start t
  obtain ⟨u,c,run,view⟩ := runs P go init ok mark (entry_high _)
  have cap := pre.output_size
  exact ⟨u,c,(Routine.seq_runs _ pre run).mono (by omega) (by omega),view⟩

end DCH.PointerMachine.Reserve
