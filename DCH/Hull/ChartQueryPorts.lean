module

public import DCH.Hull.ChartBootstrap
public import DCH.Hull.SingleChart
import Mathlib.Tactic

/-! Expose the indexed queries through the nine chart ports. Query scratch
registers are additional to the entire edit register bank. The root is copied
from a persistent register, and all persistent registers survive a query. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex
open PointerMachine
open VerticalFold (SmallReply smallPort)
open scoped Classical

variable {K L d F : ℕ}

def persistent (L) (i : Fin K) := Fin.natAdd 9 (Fin.castAdd L i)

def queryLayout (K : ℕ) (fits : d ≤ L) : Fin (3+d) ↪ Fin (9+(K+L)) where
  toFun := Fin.addCases (motive:=fun _ => Fin (9+(K+L)))
    (fun i => port (Fin.castAdd 6 i)) (fun i => Fin.natAdd 9 (Fin.natAdd K (Fin.castLE fits i)))
  inj' := by
    intro a b
    refine Fin.addCases (fun x => ?_) (fun x => ?_) a <;>
      refine Fin.addCases (fun y => ?_) (fun y => ?_) b <;>
      simp only [Fin.addCases_left,Fin.addCases_right] <;>
      intro eq <;> have := congrArg Fin.val eq <;> simp [port] at this <;>
      first | omega | apply congrArg; exact Fin.ext this

private theorem query_port (K) (fits : d ≤ L) (i : Fin 3) :
    queryLayout K fits (smallPort d i) = port (Fin.castAdd 6 i) := by
  simp [queryLayout,smallPort]

private theorem preserved (fits : d ≤ L) (i : Fin K) (a : Fin (3+d)) :
    queryLayout K fits a ≠ persistent L i := by
  refine Fin.addCases (fun x e => ?_) (fun y e => ?_) a <;>
    have := congrArg Fin.val e <;> simp [queryLayout,persistent,port] at this <;> omega

def linked (root : Fin K) (fits : d ≤ L) (P : Routine (3+d) F) : Routine (9+(K+L)) F :=
  .seq (port 0) ((Assignment.copy (persistent L root) (port 0)).routine F)
    (RegisterMap.program P (queryLayout K fits))

/-- The original private registers of the edit routine, dropping exactly
the scratch registers introduced while linking queries. -/
def retained (s : Memory (K+L) F) : Fin K → Word := fun i => s.reg (persistent L i)

theorem linked_runs (root : Fin K) (fits : d ≤ L) (P : Routine (3+d) F)
    (s : Memory (K+L) F) (p : Point) (arg : Argument s p) (time space : ℕ)
    (answer : Option Point → Prop)
    (call : ∀ z : Store (3+d) F, z.heap=s.heap → z.reg (smallPort d 0)=retained s root →
        z.reg (smallPort d 1)=.scalar p.1 → z.reg (smallPort d 2)=.scalar p.2 →
        ∃ t a, P.Runs z t time (s.size+space) ∧ t.heap=z.heap ∧ SmallReply t a ∧ answer a) :
    ∃ u a, (linked root fits P).Runs s u (time+2) (s.size+space) ∧ u.heap=s.heap ∧
      retained (K:=K) (L:=L) u=retained s ∧ PointReply u a ∧ answer a := by
  let m := s.put (port 0) (retained s root)
  let z := RegisterMap.gather (queryLayout K fits) m
  have init : ((Assignment.copy (persistent L root) (port 0)).routine F).Runs s m 1 s.size :=
    Assignment.runs rfl
  have entry (i : Fin 3) : z.reg (smallPort d i)=m.reg (port (Fin.castAdd 6 i)) := by
    simp only [z,RegisterMap.gather,Function.comp_apply,query_port]
  have ptr : z.reg (smallPort d 0)=retained s root := by
    rw [entry]; change m.reg (port 0)=_
    simp [m,Store.put]
  have input (i : Fin 3) (ne : i ≠ 0) :
      z.reg (smallPort d i)=s.reg (port (Fin.castAdd 6 i)) := by
    rw [entry]
    have diff : port (K:=K+L) (Fin.castAdd 6 i) ≠ port 0 := by
      intro eq; have hh := congrArg Fin.val eq; exact ne (Fin.ext hh)
    simp [m,Store.put,diff]
  obtain ⟨t,a,run,heap,out,ok⟩ := call z rfl ptr
    ((input 1 (by decide)).trans arg.1) ((input 2 (by decide)).trans arg.2)
  let u := RegisterMap.store (queryLayout K fits) m.reg t
  have go := RegisterMap.runs P (queryLayout K fits) m.reg run
  rw [show RegisterMap.store (queryLayout K fits) m.reg z=m from RegisterMap.store_gather ..] at go
  have slot (i : Fin 3) : u.reg (port (Fin.castAdd 6 i))=t.reg (smallPort d i) := by
    rw [←query_port K fits i]; exact RegisterMap.inside ..
  refine ⟨u,a,(Routine.seq_runs (port 0) init go).mono (by omega) (by omega),heap,?_,?_,ok⟩
  · funext i
    have ne : persistent L i ≠ port 0 := by
      intro eq; have := congrArg Fin.val eq; simp [persistent,port] at this
    exact (RegisterMap.outside _ _ _ (preserved fits i)).trans
      (show m.reg (persistent L i)=_ by simp [m,Store.put,ne,retained])
  · cases a with
    | none => exact (slot 0).trans out
    | some p => exact ⟨(slot 0).trans out.1,(slot 1).trans out.2.1,(slot 2).trans out.2.2⟩

def editLayout (K L : ℕ) := Fin.castLEEmb (show 9+K ≤ 9+(K+L) by omega)

theorem edit_runs (P : Routine (9+K) F) (s : Memory (K+L) F) {t cost peak}
    (run : P.Runs (RegisterMap.gather (editLayout K L) s) t cost peak) :
    ∃ u, (RegisterMap.program P (editLayout K L)).Runs s u cost peak ∧
      u.heap=t.heap ∧ retained (K:=K) (L:=L) u=t.extra := by
  have go := RegisterMap.runs P (editLayout K L) s.reg run
  rw [RegisterMap.store_gather] at go
  exact ⟨_,go,rfl,funext fun i => RegisterMap.inside (editLayout K L) s.reg t.reg (Fin.natAdd 9 i)⟩

end DCH.Primal.Physical.ChartIndex
