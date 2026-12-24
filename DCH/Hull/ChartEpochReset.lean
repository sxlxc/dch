module

public import DCH.Hull.ChartEpochHeaders
import Mathlib.Tactic

/-! Keep the old list and release heads in the public ports, clear
the private bank and enter the next empty local level. The controller
has no allocation and costs a constant depending on the program. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Header
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} (H : Header K)

def bank (K : ℕ) := (List.finRange K).map slot

def clear (K : ℕ) : Routine (9+K) 6 := (ClearRegisters.code (bank K)).code (port 0)

theorem clear_runs (s : Memory K 6) :
    ∃ t,(clear K).Runs s t (2*K) s.size ∧ t.heap=s.heap ∧ t.extra=(fun _ => .nil) ∧
      ∀ i,t.reg (port i)=s.reg (port i) := by
  have run := ClearRegisters.runs s (bank K) (port 0)
  rw [show (bank K).length=K by simp [bank]] at run
  refine ⟨_,run,rfl,?_,?_⟩
  · funext i
    have h : slot i∈bank K := List.mem_map.mpr ⟨i,by simp,rfl⟩
    change (if slot i∈bank K then _ else _)=_
    rw [ite_eq_left h]
  · intro i
    have h : port i∉bank K := by simp [bank,slot_ne]
    simp [ClearRegisters.clean,h]

def emptyRegs (j : ℕ) : Fin K → Word :=
  Function.update (fun _ => .nil) H.level (.scalar j)

def bump : Script (9+K) 6 :=
  .branch (.equal (port 4) (port 0)) (assign (.constant 257 (slot H.level)))
    (ops [.assignment (.constant 1 (port 0)),
      .assignment (.arithmetic .add (port 4) (port 0) (slot H.level))])

theorem bump_runs (s : Memory K 6) {j : ℕ}
    (init : s.extra=(fun _ => .nil)) (level : Level (s.reg (port 4)) j)
    (zero : s.reg (port 0)=.nil) :
    ∃ t,(H.bump.code (port 0)).Runs s t 5 s.size ∧ t.heap=s.heap ∧
      t.extra=H.emptyRegs (j+1) ∧ t.reg (port 3)=s.reg (port 3) ∧
      t.reg (port 5)=s.reg (port 5) ∧ t.reg (port 6)=s.reg (port 6) := by
  let v := if s.reg (port 4)=.nil then Word.nil else Word.scalar 1
  let t := (s.put (port 0) v).put (slot H.level) (.scalar ↑(j+1))
  have eval_ : H.bump.exec s=some t := by
    rcases level with ⟨rfl,nil⟩|scalar
    · simp [bump,Script.exec,Comparison.target,assign,Atom.exec,Assignment.eval,nil,zero,t,v,
        show s.put (port 0) .nil=s by rw [←zero];simp [Store.put]]
    · simp [bump,Script.exec,Comparison.target,ops,Atom.exec,Assignment.eval,Arithmetic.eval,
        Store.put,port_diff,zero,scalar,t,v]
  refine ⟨_,(H.bump.sound (port 0) eval_).1,rfl,?_,?_⟩
  · funext i
    change t.reg (slot i)=_
    by_cases eq : i=H.level
    · subst i
      simp [t,Store.put,emptyRegs]
    · have ne : slot i≠slot H.level := by simp [slot,eq]
      have saved : s.reg (slot i)=.nil := congrFun init i
      simp [t,Store.put,emptyRegs,eq,ne,Function.update_of_ne (slot_ne _ _),saved]
  · simp [t,Store.put,Function.update_of_ne (Ne.symm (slot_ne _ _)),port_diff]

def prepare : Routine (9+K) 6 :=
  .seq (port 0) (H.heads.code (port 0)) (.seq (port 0) (H.save.code (port 0))
    (.seq (port 0) ((normalize K).code (port 0)) (.seq (port 0) (clear K)
      (H.bump.code (port 0)))))

theorem prepare_runs (s : Memory K 6) {j n : ℕ}
    (level : Level (s.extra H.level) j) (live : Count (s.extra H.live) n) :
    ∃ t,H.prepare.Runs s t (2*K+20) s.size ∧ t.heap=s.heap ∧ t.extra=H.emptyRegs (j+1) ∧
      t.reg (port 3)=.scalar n ∧ t.reg (port 5)=s.extra H.points ∧
      t.reg (port 6)=s.extra H.arena := by
  obtain ⟨a,copy,ha,ra,la,fa⟩ := H.heads_runs s
  obtain ⟨b,save_,hb,nb,eb,zb,lb,fb⟩ := H.save_runs a
  rw [ra] at nb eb
  obtain ⟨c,num,hc,nc,ec,zc,lc,fc⟩ := normalize_runs b (n:=n) (nb.symm ▸ live) zb
  obtain ⟨d,erase,hd,rd,pd⟩ := clear_runs c
  obtain ⟨t,grow,ht,rt,nt,lt,ft⟩ := H.bump_runs d (j:=j) rd
    (by rw [pd,ec,eb];exact level) ((pd 0).trans zc)
  have go := Routine.seq_runs (port 0) copy (Routine.seq_runs (port 0) save_
    (Routine.seq_runs (port 0) num (Routine.seq_runs (port 0) erase grow)))
  refine ⟨t,go.mono (by omega) ?_,ht.trans (hd.trans (hc.trans (hb.trans ha))),rt,?_⟩
  · simp [Store.size,ha,hb,hc,hd]
  · rw [nt,lt,ft,pd,pd,pd,nc,lc,fc,lb,fb,la,fa]
    exact ⟨rfl,rfl,rfl⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Header
