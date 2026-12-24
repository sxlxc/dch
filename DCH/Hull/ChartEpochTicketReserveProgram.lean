module

public import DCH.Hull.ChartEpochTicketReserveIssue
import Mathlib.Tactic

/-! A fixed controller implements soft release and exact address reuse within one call. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve
open HeapFrame RecordFields FingerTree.Code.Flow FingerTree.Code.Link
open scoped Classical

abbrev Site (R : ℕ) := Unit ⊕ (Σ r : Fin R, Fin (issue r).labels ⊕ Fin (free r).labels)
abbrev Pos (P : Routine R 6) := Fin P.labels × Site R
abbrev Label (P : Routine R 6) := Fin (Fintype.card (Pos P))

def label (P : Routine R 6) (i : Fin P.labels) (l : Site R) : Label P := Fintype.equivFin (Pos P) (i,l)
def entry (P : Routine R 6) (i : Fin P.labels) := label P i (.inl ())
def allocPC (P : Routine R 6) (i : Fin P.labels) (r : Fin R) (l : Fin (issue r).labels) :=
  label P i (.inr ⟨r,.inl l⟩)
def releasePC (P : Routine R 6) (i : Fin P.labels) (r : Fin R) (l : Fin (free r).labels) :=
  label P i (.inr ⟨r,.inr l⟩)

def jump (R : ℕ) (k : L) : Instruction (Fin (R+4)) F L := .equal (Arena.head R) (Arena.head R) k k

def continuation (P : Routine R 6) (i : Fin P.labels) := match P.code i with
  | .alloc _ j | .release _ j => entry P j
  | _ => entry P i

def ordinary (P : Routine R 6) := (RecordFields.routine P 2).bank 4

def dispatch (P : Routine R 6) (i : Fin P.labels) : Instruction (Fin (R+4)) (Fin 8) (Label P) :=
  match P.code i with
  | .alloc r _ => jump R (allocPC P i r (issue r).first)
  | .release r _ => jump R (releasePC P i r (free r).first)
  | _ => rename (entry P) ((ordinary P).code i)

def body (P : Routine R 6) (i : Fin P.labels) (site : Site R) : Instruction (Fin (R+4)) (Fin 8) (Label P) :=
  match site with
  | .inl _ => dispatch P i
  | .inr ⟨r,.inl l⟩ => match (issue r).code l with
    | .halt => jump R (continuation P i)
    | op => rename (allocPC P i r) op
  | .inr ⟨r,.inr l⟩ => match (free r).code l with
    | .halt => jump R (continuation P i)
    | op => rename (releasePC P i r) op

def program (P : Routine R 6) : Routine (R+4) 8 :=
  ⟨Fintype.card (Pos P),entry P P.first,fun j => let x := (Fintype.equivFin (Pos P)).symm j;body P x.1 x.2⟩

@[simp] theorem at_label (P : Routine R 6) (i : Fin P.labels) (l : Site R) :
    (program P).code (label P i l)=body P i l := by simp [program,label]

theorem jump_step (P : Routine (R+4) 8) (i j : Fin P.labels) (s : Host R) (code : P.code i=jump R j) :
    P.machine.step (P.state i s)=some (P.state j s) := by simp [Routine.machine,Routine.state,PointerMachine.step,code,jump]

private theorem embed_run (P : Routine R 6) (B : Routine (R+4) 8) (i j : Fin P.labels)
    (pack : Fin B.labels→Label P) (enter : (program P).code (entry P i)=jump R (pack B.first))
    (live : ∀ l,B.code l≠.halt → (program P).code (pack l)=rename pack (B.code l))
    (halted : ∀ l,B.code l=.halt → (program P).code (pack l)=jump R (entry P j))
    {s t k p} (run : B.Runs s t k p) :
    Trace (program P).machine ((program P).state (entry P i) s) ((program P).state (entry P j) t) (k+2) p := by
  obtain ⟨last,done_,walk⟩ := run
  have first := jump_step (program P) _ _ s enter
  have mid := Routine.lift_trace B (program P) pack live walk
  have last_ := jump_step (program P) _ _ t (halted _ done_)
  have rt : B.Runs s t k p := ⟨last,done_,walk⟩
  have hs := rt.input_size
  have ht := rt.output_size
  have all_ := (Trace.step first mid).then_ (Trace.step last_ (.refl _))
  exact all_.weaken (by omega) (by change max (max s.size p) (max t.size t.size)≤p;omega)

theorem embed_alloc (P : Routine R 6) {i j r} (op : P.code i=.alloc r j) {s t k p}
    (run : (issue r).Runs s t k p) :
    Trace (program P).machine ((program P).state (entry P i) s) ((program P).state (entry P j) t) (k+2) p := by
  apply embed_run P (issue r) i j (allocPC P i r) _ _ _ run
  · simp [entry,dispatch,body,op];rfl
  · intro l live;cases h : (issue r).code l <;> simp_all [allocPC,body] <;> rfl
  · intro l stopped;simp [allocPC,body,stopped,continuation,op];rfl

theorem embed_release (P : Routine R 6) {i j r} (op : P.code i=.release r j) {s t k p}
    (run : (free r).Runs s t k p) :
    Trace (program P).machine ((program P).state (entry P i) s) ((program P).state (entry P j) t) (k+2) p := by
  apply embed_run P (free r) i j (releasePC P i r) _ _ _ run
  · simp [entry,dispatch,body,op];rfl
  · intro l live;cases h : (free r).code l <;> simp_all [releasePC,body] <;> rfl
  · intro l stopped;simp [releasePC,body,stopped,continuation,op];rfl

end DCH.PointerMachine.Reserve
