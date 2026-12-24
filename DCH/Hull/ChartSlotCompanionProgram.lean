module

public import DCH.Hull.ChartSlotCompanionAccess
import Mathlib.Tactic

/-! Compile the wide instruction stream, expanding each access into its checked routine. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
open PointerMachine HeapFrame FingerTree.Code.Flow
open Merger.Physical.BridgeCode (Script Atom ops assign)
open scoped Classical

variable {R i j z b n : ℕ} {H K : Rows 11} {h k : Rows 9} {xs : Links}
  {w t : Word} {v : Fields} {r : Record}

open FingerTree.Code.Link
abbrev Native (R : ℕ) := Routine R 11
abbrev Job (R : ℕ) := Bool × Fin R × Fin 11 × Fin R
def action (q : Job R) : Call R :=
  if q.1 then write q.2.1 q.2.2.1 q.2.2.2 else read q.2.1 q.2.2.1 q.2.2.2
abbrev Site (R : ℕ) := Unit ⊕ (Σ q : Job R, Fin (action q).labels)
abbrev Pos (P : Native R) := Fin P.labels × Site R
abbrev Label (P : Native R) := Fin (Fintype.card (Pos P))

def label (P : Native R) (i : Fin P.labels) (l : Site R) : Label P :=
  Fintype.equivFin (Pos P) (i,l)
def entry (P : Native R) (i : Fin P.labels) := label P i (.inl ())
def subPC (P : Native R) (i : Fin P.labels) (q : Job R) (l : Fin (action q).labels) :=
  label P i (.inr ⟨q,l⟩)
def jump (R : ℕ) (k : L) : Instruction (Fin (R+6)) F L :=
  .equal (head R) (head R) k k

def continuation (P : Native R) (i : Fin P.labels) := match P.code i with
  | .read _ _ _ j | .write _ _ _ j => entry P j
  | _ => entry P i

def enter (P : Native R) (i : Fin P.labels) (q : Job R) :
    Instruction (Scratch R) (Fin 9) (Label P) :=
  jump R (subPC P i q (action q).first)

def dispatch (P : Native R) (i : Fin P.labels) :
    Instruction (Scratch R) (Fin 9) (Label P) :=
  match P.code i with
  | .halt => .halt
  | .read p f d _ => enter P i (false,p,f,d)
  | .write p f d _ => enter P i (true,p,f,d)
  | .clear d j => .clear (port d) (entry P j)
  | .constant x d j => .constant x (port d) (entry P j)
  | .arithmetic op a b d j => .arithmetic op (port a) (port b) (port d) (entry P j)
  | .copy p d j => .copy (port p) (port d) (entry P j)
  | .alloc d j => .alloc (port d) (entry P j)
  | .release .. => .halt
  | .equal a b j k => .equal (port a) (port b) (entry P j) (entry P k)
  | .less a b j k => .less (port a) (port b) (entry P j) (entry P k)

def body (P : Native R) (i : Fin P.labels) (site : Site R) :
    Instruction (Scratch R) (Fin 9) (Label P) :=
  match site with
  | .inl _ => dispatch P i
  | .inr ⟨q,l⟩ => match (action q).code l with
    | .halt => jump R (continuation P i)
    | op => rename (subPC P i q) op

def program (P : Native R) : Call R :=
  ⟨Fintype.card (Pos P),entry P P.first,fun j =>
    let x := (Fintype.equivFin (Pos P)).symm j;body P x.1 x.2⟩
@[simp] theorem at_label (P : Native R) (i : Fin P.labels) (l : Site R) :
    (program P).code (label P i l)=body P i l := by simp [program,label]

theorem jump_step (P : Call R) (i j : Fin P.labels) (s : Machine R) (code : P.code i=jump R j) :
    P.machine.step (P.state i s)=some (P.state j s) := by simp [Routine.machine,Routine.state,PointerMachine.step,code,jump]

private theorem embed_run (P : Native R) (B : Call R) (i j : Fin P.labels)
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


theorem embed (P : Native R) (q : Job R) {i j}
    (start : dispatch P i=enter P i q) (end_ : continuation P i=entry P j)
    {s t k p} (run : (action q).Runs s t k p) :
    Trace (program P).machine ((program P).state (entry P i) s)
      ((program P).state (entry P j) t) (k+2) p := by
  apply embed_run P (action q) i j (subPC P i q) _ _ _ run
  · simp [entry,body,start,enter];rfl
  · intro l live;cases h : (action q).code l <;> simp_all [subPC,body] <;> rfl
  · intro l stopped;simp [subPC,body,stopped,end_];rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Companion
