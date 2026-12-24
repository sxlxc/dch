module

public import DCH.Hull.ChartSlotReserveIssue
import Mathlib.Tactic

/-! Compile ordinary nine-field instructions and substitute charged allocation and release paths. -/
@[expose] public section
noncomputable section
namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame RecordFields FingerTree.Code.Flow FingerTree.Code.Link
open scoped Classical

abbrev Site (R : ℕ) := Unit ⊕ (Σ r : Fin R, Fin (issue r).labels ⊕ Fin (free r).labels)
abbrev Pos (P : Routine R 9) := Fin P.labels × Site R
abbrev Label (P : Routine R 9) := Fin (Fintype.card (Pos P))

def label (P : Routine R 9) (i : Fin P.labels) (l : Site R) : Label P := Fintype.equivFin (Pos P) (i,l)
def entry (P : Routine R 9) (i : Fin P.labels) := label P i (.inl ())
def allocPC (P : Routine R 9) (i : Fin P.labels) (r : Fin R) (l : Fin (issue r).labels) :=
  label P i (.inr ⟨r,.inl l⟩)
def releasePC (P : Routine R 9) (i : Fin P.labels) (r : Fin R) (l : Fin (free r).labels) :=
  label P i (.inr ⟨r,.inr l⟩)

def jump (R : ℕ) (k : L) : Instruction (Fin (R+4)) F L := .equal (Arena.head R) (Arena.head R) k k

def continuation (P : Routine R 9) (i : Fin P.labels) := match P.code i with
  | .alloc _ j | .release _ j => entry P j
  | _ => entry P i

def ordinary (P : Routine R 9) := (RecordFields.routine P 2).bank 4

def dispatch (P : Routine R 9) (i : Fin P.labels) : Instruction (Fin (R+4)) (Fin 11) (Label P) :=
  match P.code i with
  | .alloc r _ => jump R (allocPC P i r (issue r).first)
  | .release r _ => jump R (releasePC P i r (free r).first)
  | _ => rename (entry P) ((ordinary P).code i)

def body (P : Routine R 9) (i : Fin P.labels) (site : Site R) : Instruction (Fin (R+4)) (Fin 11) (Label P) :=
  match site with
  | .inl _ => dispatch P i
  | .inr ⟨r,.inl l⟩ => match (issue r).code l with
    | .halt => jump R (continuation P i)
    | op => rename (allocPC P i r) op
  | .inr ⟨r,.inr l⟩ => match (free r).code l with
    | .halt => jump R (continuation P i)
    | op => rename (releasePC P i r) op

def program (P : Routine R 9) : Routine (R+4) 11 :=
  ⟨Fintype.card (Pos P),entry P P.first,fun j => let x := (Fintype.equivFin (Pos P)).symm j;body P x.1 x.2⟩

@[simp] theorem at_label (P : Routine R 9) (i : Fin P.labels) (l : Site R) :
    (program P).code (label P i l)=body P i l := by simp [program,label]

theorem jump_step (P : Routine (R+4) 11) (i j : Fin P.labels) (s : Host R) (code : P.code i=jump R j) :
    P.machine.step (P.state i s)=some (P.state j s) := by simp [Routine.machine,Routine.state,PointerMachine.step,code,jump]

private theorem embed_run (P : Routine R 9) (B : Routine (R+4) 11) (i j : Fin P.labels)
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

theorem embed_alloc (P : Routine R 9) {i j r} (op : P.code i=.alloc r j) {s t k p}
    (run : (issue r).Runs s t k p) :
    Trace (program P).machine ((program P).state (entry P i) s) ((program P).state (entry P j) t) (k+2) p := by
  apply embed_run P (issue r) i j (allocPC P i r) _ _ _ run
  · simp [entry,dispatch,body,op];rfl
  · intro l live;cases h : (issue r).code l <;> simp_all [allocPC,body] <;> rfl
  · intro l stopped;simp [allocPC,body,stopped,continuation,op];rfl

theorem embed_release (P : Routine R 9) {i j r} (op : P.code i=.release r j) {s t k p}
    (run : (free r).Runs s t k p) :
    Trace (program P).machine ((program P).state (entry P i) s) ((program P).state (entry P j) t) (k+2) p := by
  apply embed_run P (free r) i j (releasePC P i r) _ _ _ run
  · simp [entry,dispatch,body,op];rfl
  · intro l live;cases h : (free r).code l <;> simp_all [releasePC,body] <;> rfl
  · intro l stopped;simp [releasePC,body,stopped,continuation,op];rfl

end DCH.PointerMachine.Reserve9

namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Arena Merger.Physical.BridgeCode
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

theorem Shape.write (old : Shape z a b h k) (f : Fin 9) (w : Word) (rd : h.lookup i=some r)
    (hit : k.lookup i=some v) (data : dataFields v=r) :
    Shape z a b (h.insert i (Function.update r f w)) (k.insert i (Function.update v (Fin.castAdd 2 f) w)) := by
  have alive := Finmap.mem_of_lookup_eq_some rd
  have ne6 : (9 : Fin 11)≠Fin.castAdd 2 f := by fin_cases f <;> decide
  have ne7 : (10 : Fin 11)≠Fin.castAdd 2 f := by fin_cases f <;> decide
  refine ⟨by rw [high_at _ _ alive];exact old.cap,old.low,old.bound,
    (high_at _ _ (Finmap.mem_of_lookup_eq_some hit) _).trans old.limit,?_,?_⟩
  · intro j x val
    by_cases eq : j=i
    · subst j;rw [Finmap.lookup_insert] at val;obtain rfl := Option.some.inj val
      refine ⟨_,Finmap.lookup_insert _,?_⟩
      funext q
      by_cases same : q=f
      · subst q;simp [dataFields]
      rw [←data,Function.update_of_ne same];exact Function.update_of_ne (Fin.castAdd_inj.not.mpr same) ..
    rw [Finmap.lookup_insert_of_ne _ eq] at val ⊢
    exact old.data j x val
  intro j l u
  obtain ⟨p,found,tag,link⟩ := old.links j l u
  by_cases eq : j=i
  · subst j;obtain rfl := Option.some.inj (found.symm.trans hit)
    exact ⟨_,Finmap.lookup_insert _,by simpa [marked,alive,ne7] using tag,
      (Function.update_of_ne ne6 ..).trans link⟩
  exact ⟨p,(Finmap.lookup_insert_of_ne _ eq).trans found,by simpa [marked,eq] using tag,link⟩

theorem View.put (old : View z a b s t) (r : Fin R) (w : Word) :
    View z a b (s.put r w) (t.put (port r) w) := by
  refine ⟨old.shape,?_,(Function.update_of_ne (port_ne r 0).symm ..).trans old.hi,
    (Function.update_of_ne (port_ne r 1).symm ..).trans old.free,
    (Function.update_of_ne (port_ne r 3).symm ..).trans old.nil_⟩
  intro j
  by_cases eq : j=r
  · subst j;simp [Store.put]
  have ne : port j≠port r := by simp [port,eq]
  simp [Store.put,Function.update_of_ne eq,Function.update_of_ne ne,old.ports]

theorem View.write (old : View z a b s t) (f : Fin 9) (w : Word) (rd : s.heap.lookup i=some r)
    (hit : t.heap.lookup i=some v) (data : dataFields v=r) :
    View z a b ⟨s.reg,s.heap.insert i (Function.update r f w)⟩
      ⟨t.reg,t.heap.insert i (Function.update v (Fin.castAdd 2 f) w)⟩ :=
  ⟨old.shape.write f w rd hit data,old.ports,old.hi,old.free,old.nil_⟩

end DCH.PointerMachine.Reserve9

namespace DCH.PointerMachine.Reserve9
open Reserve (high lt missing high_insert high_at nextFree Sealed Inside)
open HeapFrame Protection FingerTree.Code.Flow
open Arena (port Plain dataFields)
open scoped Classical

variable {R : ℕ} {h : Rows 9} {k : Rows 11} {z a b i : ℕ}

variable {s : State R} {t : Host R} {v : Row} {r : Data}

theorem ordinary_step (P : Routine R 9) {x y : P.machine.State}
    (old : View z a b (data x) t) (plain : Plain (P.code x.pc)) (run : P.machine.step x=some y) :
    ∃u,View z a b (data y) u ∧ (program P).machine.step
      ((program P).state (entry P x.pc) t)=some ((program P).state (entry P y.pc) u) := by
  obtain ⟨i,g,h⟩ := x
  change View z a b ⟨g,h⟩ t at old
  have port_ (j) : t.reg (Fin.castAdd 4 j)=g j := old.ports j
  change Plain (P.code i) at plain
  cases op : P.code i with
  | alloc _ _ | release _ _ => simp [op,Plain] at plain
  | halt => simp [PointerMachine.step,Routine.machine,op] at run
  | clear d j | constant _ d j | copy _ d j =>
    simp [PointerMachine.step,Routine.machine,op] at run
    subst y
    refine ⟨_,old.put d _,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,Store.put,port_,port]
  | equal u v j k =>
    simp [PointerMachine.step,Routine.machine,op] at run
    subst y
    refine ⟨t,old,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,port_]
    congr 1
    exact (apply_ite (fun x => label P x (.inl ())) ..).symm
  | arithmetic _ u v d j =>
    cases x₀ : g u <;> cases y₀ : g v <;> simp [PointerMachine.step,Routine.machine,op,x₀,y₀] at run
    subst y
    refine ⟨_,old.put d _,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,port_,x₀,y₀,Store.put,port]
  | less u v j k =>
    cases x₀ : g u <;> cases y₀ : g v <;> simp [PointerMachine.step,Routine.machine,op,x₀,y₀] at run
    subst y
    refine ⟨t,old,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,port_,x₀,y₀]
    congr 1
    exact (apply_ite (fun x => label P x (.inl ())) ..).symm
  | read u f d j =>
    cases x₀ : g u <;> simp [PointerMachine.step,Routine.machine,op,x₀] at run
    rename_i addr
    cases rd : h.lookup addr <;> simp [rd] at run
    rename_i r
    subst y
    obtain ⟨v,hit,same⟩ := old.shape.data _ _ rd
    have eq : v (Fin.castAdd 2 f)=r f := congrFun same f
    refine ⟨_,old.put d _,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,port_,x₀,hit,eq,Store.put,port]
  | write u f d j =>
    cases x₀ : g u <;> simp [PointerMachine.step,Routine.machine,op,x₀] at run
    rename_i addr
    cases rd : h.lookup addr <;> simp [rd] at run
    rename_i r
    subst y
    obtain ⟨v,hit,same⟩ := old.shape.data _ _ rd
    refine ⟨_,old.write f (g d) rd hit same,?_⟩
    simp [PointerMachine.step,Routine.machine,Routine.state,entry,body,dispatch,op,ordinary,
      RecordFields.routine,Routine.bank,Instruction.registers,FingerTree.Code.Link.rename,
      RecordFields.fields,port_,x₀,hit]

end DCH.PointerMachine.Reserve9
