module

public import DCH.Hull.ChartSlotReserveProgram
import Mathlib.Tactic

/-! Simulate the whole trace. Each descent of the free suffix spends potential proportional to the decrease in the highest live address. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Protection FingerTree.Code.Flow
open Arena (port Plain dataFields)
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

def Segment (P : Routine R 9) (z b : ℕ) (x y : P.machine.State) (t : Host R) :=
  ∃u c l,View z (high y.heap) c (data y) u ∧
    l+12*high y.heap ≤ 44+12*high x.heap ∧
    Trace (program P).machine ((program P).state (entry P x.pc) t)
      ((program P).state (entry P y.pc) u) l (t.size+1) ∧ u.size≤t.size+1 ∧ b≤c

theorem segment (P : Routine R 9) {x y : P.machine.State}
    (old : View z (high x.heap) b (data x) t)
    (floor : z<high y.heap) (run : P.machine.step x=some y) :
    Segment P z b x y t := by
  by_cases plain : Plain (P.code x.pc)
  · obtain ⟨u,view,go⟩ := ordinary_step P old plain run
    have eq : high y.heap=high x.heap := by rw [high,Arena.ordinary_keys run plain];rfl
    have code : Plain ((program P).machine.code ((program P).state (entry P x.pc) t).pc) := by
      change Plain ((program P).code (label P x.pc _))
      rw [at_label]
      cases op : P.code x.pc <;>
        simp_all only [Plain,body,dispatch,ordinary,RecordFields.routine,Routine.bank,
          RecordFields.fields,Instruction.registers,FingerTree.Code.Link.rename]
    have size : u.size=t.size := congrArg Finset.card (Arena.ordinary_keys go code)
    refine ⟨u,b,1,by rw [eq];exact view,by rw [eq];omega,?_,by omega,le_rfl⟩
    exact (Trace.step go (Trace.refl _)).weaken le_rfl
      (show max t.size u.size≤t.size+1 by omega)
  cases op : P.code x.pc <;> simp [Plain,op] at plain
  · rename_i r j
    simp [PointerMachine.step,Routine.machine,op] at run
    subst y
    obtain ⟨u,go,after_⟩ := issue_runs old r
    have h : high (x.heap.insert x.fresh (fun _ => Word.nil))=high x.heap+1 := by
      rw [high_insert]
      exact max_eq_left (Nat.le_succ _)
    refine ⟨u,max (high x.heap+1) b,32,?_,?_,embed_alloc P op go,go.output_size,le_max_right ..⟩
    · dsimp only;rw [h];exact after_
    dsimp only;rw [h];omega
  · rename_i r j
    cases ptr : x.reg r <;> simp [PointerMachine.step,Routine.machine,op,ptr] at run
    rename_i a
    by_cases mem : a∈x.heap <;> simp [guard,mem] at run
    subst y
    obtain ⟨u,go,after_⟩ := free_runs (r:=r) old ptr mem floor
    have le : high (x.heap.erase a)≤high x.heap := by
      apply Finset.sup_le
      intro i hi
      exact lt (Finmap.mem_erase.mp hi).2
    exact ⟨u,_,_,after_,by dsimp only [data];omega,(embed_release P op go).weaken le_rfl
      (Nat.le_succ _),go.output_size.trans (Nat.le_succ _),le_rfl⟩

end DCH.PointerMachine.Reserve9

namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Protection FingerTree.Code.Flow
open Arena (port Plain dataFields)
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

variable {D : Finset ℕ} {cost peak : ℕ}

theorem trace (P : Routine R 9) {x y : P.machine.State}
    (path : Trace P.machine x y cost peak) (old : View z (high x.heap) b (data x) t)
    (guarded : Guard D (data x)) (marker : z∈D) :
    ∃u c l,View z (high y.heap) c (data y) u ∧
      l+12*high y.heap ≤ 44*cost+12*high x.heap ∧
      Trace (program P).machine ((program P).state (entry P x.pc) t)
        ((program P).state (entry P y.pc) u) l (t.size+cost) := by
  induction path generalizing b t with
  | refl x => exact ⟨t,b,0,old,by omega,.refl _⟩
  | @step x y v k p run path ih =>
    have ok := (Protection.step guarded run).1
    have floor : z<high y.heap := lt (ok.live marker)
    obtain ⟨u,c,l,more,pay,first,size,_⟩ := segment P old floor run
    obtain ⟨w,d,j,last,paid,rest⟩ := ih more ok
    exact ⟨w,d,l+j,last,by omega,(first.then_ rest).weaken le_rfl (by omega)⟩
  | weaken _ low _ ih =>
    obtain ⟨w,d,j,last,paid,go⟩ := ih old guarded
    exact ⟨w,d,j,last,by omega,go.weaken le_rfl (by omega)⟩

theorem runs (P : Routine R 9) {u : State R} (path : P.Runs s u cost peak)
    (old : View z (high s.heap) b s t) (guarded : Guard D s) (marker : z∈D)
    (start : high s.heap=z+1) :
    ∃w c,(program P).Runs t w (44*cost) (t.size+cost) ∧ View z (high u.heap) c u w := by
  obtain ⟨j,halt,walk⟩ := path
  obtain ⟨w,c,l,last,paid,go⟩ := trace P walk old guarded marker
  have low : z<high u.heap := last.shape.low
  change l+12*high u.heap≤44*cost+12*high s.heap at paid
  refine ⟨w,c,⟨entry P j,?_,go.weaken (by omega) le_rfl⟩,last⟩
  simp [entry,body,dispatch,ordinary,RecordFields.routine,Routine.bank,halt,RecordFields.fields,
    Instruction.registers,FingerTree.Code.Link.rename];rfl

end DCH.PointerMachine.Reserve9

namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Protection FingerTree.Code.Flow
open Arena (port Plain dataFields head prev null blankPtr project)
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

def floorRow (z : ℕ) : Row := Function.update (fun _ => .nil) 10 (.ptr z)
def entryState (t : Host R) : State R :=
  ⟨fun j => t.reg (port j),(project t.heap).insert (high t.heap) (fun _ => .nil)⟩
def initialized (t : Host R) : Host R :=
  let z := high t.heap
  let u := ((t.put (head R) (.ptr z)).put (prev R) .nil).put (null R) .nil
  {u with heap:=t.heap.insert z (floorRow z)}

def initRegs (R : ℕ) : Steps R :=
  Merger.Physical.BridgeCode.ops [.write (head R) 10 (head R),
    .assignment (.clear (prev R)),.assignment (.clear (null R))]
def setup (R : ℕ) : Op R := .seq (head R)
  (blankPtr (R:=R) (F:=9) (head R)) ((initRegs R).code (head R))

def call (P : Routine R 9) : Op R := .seq (head R) (setup R) (program P)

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
  have alloc : (blankPtr (R:=R) (F:=9) (head R)).Runs t u 1 (t.size+1) :=
    Arena.blankPtr_runs (R:=R) (F:=9) t _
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

theorem call_runs (P : Routine R 9) {D : Finset ℕ} {cost peak : ℕ}
    (ok : Guard D (entryState t)) (mark : high t.heap∈D)
    (go : P.Runs (entryState t) s cost peak) :
    ∃u b,(call P).Runs t u (44*cost+9) (t.size+1+cost) ∧
      View (high t.heap) (high s.heap) b s u := by
  obtain ⟨pre,init⟩ := start t
  obtain ⟨u,c,run,view⟩ := runs P go init ok mark (entry_high _)
  have cap := pre.output_size
  exact ⟨u,c,(Routine.seq_runs _ pre run).mono (by omega) (by omega),view⟩

end DCH.PointerMachine.Reserve9

namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Protection FingerTree.Code.Flow
open Arena (port Plain dataFields head prev null blankPtr project)
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

open RecordFields FingerTree.Code.Link

theorem growing_blank (r : Fin (R+4)) : Growing (blankPtr (R:=R) (F:=9) r) := by
  intro i
  simp only [blankPtr]
  split <;> trivial

theorem growing_issue (r : Fin R) : Growing (issue r) :=
  ((growing_blank _).branch (script_effect true _ _) _).seq (script_effect true _ _) _

theorem growing_free (r : Fin R) : Growing (free r) :=
  (script_effect true _ _).seq ((script_effect true _ _).loop _ _) _

theorem growing_program (P : Routine R 9) : Growing (program P) := by
  intro pc
  let pair := (Fintype.equivFin (Pos P)).symm pc
  change Allowed true (body P pair.1 pair.2)
  generalize pair.1=i
  generalize pair.2=l
  rcases l with _|⟨r,j|k⟩
  · cases op : P.code i <;> simp [body,dispatch,op,ordinary,RecordFields.routine,Routine.bank,
      Instruction.registers,RecordFields.fields,jump,rename,Allowed]
  · have ok := growing_issue r j
    cases op : (issue r).code j <;> simp_all [body,Allowed,jump,rename]
  · have ok := growing_free r k
    cases op : (free r).code k <;> simp_all [body,Allowed,jump,rename]

theorem growing_call (P : Routine R 9) : Growing (call P) :=
  ((growing_blank _).seq (script_effect true _ _) _).seq (growing_program P) _

end DCH.PointerMachine.Reserve9

namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open Protection HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

variable {D : Finset ℕ}
theorem entry_guard (ok : Sealed D t) :
    Guard (insert (high t.heap) D) (entryState t) := by
  let z := high t.heap
  have fresh : z∉t.heap.keys := missing le_rfl
  have avoid {w : Word} (valid : Inside (t.heap.keys \ D) w) :
      Avoid (insert z D) w := by
    intro i hit eq
    obtain ⟨low,off⟩ := Finset.mem_sdiff.mp (valid i eq)
    exact (Finset.mem_insert.mp hit).elim (fun e => fresh (e ▸ low)) off
  refine ⟨?_,fun i => avoid (ok.ports _),?_⟩
  · intro i hi
    change i∈(project t.heap).insert z (fun _ => Word.nil)
    refine Finmap.mem_insert.mpr ((Finset.mem_insert.mp hi).imp id ?_)
    intro hit
    change i∈(project t.heap (F:=9)).keys
    rw [project_keys]
    exact ok.valid hit
  intro i r miss rd
  obtain ⟨ne,off⟩ := not_or.mp (mt Finset.mem_insert.mpr miss)
  simp only [entryState,Finmap.lookup_insert_of_ne _ ne,project_lookup] at rd
  obtain ⟨v,hit,rfl⟩ := Option.map_eq_some_iff.mp rd
  exact fun i => avoid (ok.rows off hit (Fin.castAdd 2 i))

end DCH.PointerMachine.Reserve9
