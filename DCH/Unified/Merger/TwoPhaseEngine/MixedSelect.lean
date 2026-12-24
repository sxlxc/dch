module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedReverse
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open MergerBands CertRefine ColumnRay PerturbCmp Overlay Fusion Refine Refine.Stationary
open TieBookWrapper (Heap)
open scoped Classical

abbrev Buffer := Stationary.Mem
abbrev Routine₁ := Stationary.Code
def bank (m : Machine) : Routine₁ := ((m.bank R_tp).bank R_tp).bank 1
def load (s : State) (a b : Contact.Bank) (w : Word) := extend (packScan s a b) w
def reg (i : Fin R_tp) := Fin.castAdd 1 (primary i)

theorem get (s : State) (a b : Contact.Bank) (w : Word) (i) :
    (load s a b w).reg (reg i) = s.reg i :=
  (Banks.left_reg ..).trans (packScan.get ..)

theorem unpack (t : Buffer) : ∃ s a b w, t = load s a b w := by
  let g := t.base (R:=Stationary.width) (K:=1)
  let v := g.base (R:=R_tp+R_tp) (K:=R_tp)
  let s := v.base (R:=R_tp) (K:=R_tp)
  have one : s.extend (v.extra (R:=R_tp) (K:=R_tp)) = v := Store.extend_base _
  have two : v.extend (g.extra (R:=R_tp+R_tp) (K:=R_tp)) = g := Store.extend_base _
  have three : g.extend (t.extra (R:=Stationary.width) (K:=1)) = t := Store.extend_base _
  refine ⟨s,v.extra (R:=R_tp) (K:=R_tp),g.extra (R:=R_tp+R_tp) (K:=R_tp),t.extra (R:=Stationary.width) (K:=1) 0,?_⟩
  unfold load extend packScan
  rw [one,two]
  refine three.symm.trans (congrArg g.extend ?_)
  exact funext fun i => congrArg _ (Subsingleton.elim _ _)

variable {s t : State} {z : SiteData} {p q l r w : Word} {k cap : ℕ}

theorem bank_runs {m : Machine} (a b : Contact.Bank) (old : Word) (go : m.Runs s t k cap) :
    (bank m).Runs (load s a b old) (load t a b old) k cap :=
  ((m.bank R_tp).bank R_tp).bank_runs (fun _ : Fin 1 => old)
    ((m.bank R_tp).bank_runs b (m.bank_runs a go))

def test (d : Bool) : Machine := .seq (port 27)
  (rConst (Candidate.openCode d) (port 7)) (setup.toRoutine (port 27))

def checked (d : Bool) (s : State) (z : SiteData) :=
  current (s.put (port 7) (.scalar (Candidate.openCode d))) z

def body (d : Bool) : Routine₁ := .seq (reg (port 27)) (bank (test d))
  (ifEq (reg (slot (arg 4))) (reg (port 7)) (bank reuseRoutine) runCell)

def sweep (d : Bool) : Routine₁ := repeatWhileNeq cur stop (reg (port 27)) (body d)

theorem check_runs (d : Bool) (head : s.reg (port 0) = .ptr z.addr)
    (rd : s.heap.lookup z.addr = some (siteRow z p q l r w)) :
    (test d).Runs s (checked d s z) 55 s.size := by
  let v := s.put (port 7) (.scalar (Candidate.openCode d))
  have ptr : v.reg (port 0) = .ptr z.addr := by simp +decide [v,Store.put,head]
  exact (Routine.seq_runs _ (rConst_runs s _ _) (setup_runs ptr rd)).mono le_rfl (max_le le_rfl le_rfl)

theorem checked.head (d : Bool) (s : State) (z : SiteData) :
    (checked d s z).reg (port 0) = s.reg (port 0) := by
  simp +decide [checked,current,putFlags,Store.put]

theorem checked.saved (d : Bool) (s : State) (z : SiteData) (i : Fin R_core)
    (one : i ≠ arg 1) (four : i ≠ arg 4) :
    DisjointCoreTwoPhase.saved (checked d s z) i = DisjointCoreTwoPhase.saved s i := by
  rw [checked,current_saved _ _ _ one four]
  exact Function.update_of_ne (apart _ _) ..

theorem checked.test (d : Bool) (s : State) (z : SiteData) (a b : Contact.Bank) (old : Word)
    (left : z.leftUsed = false) (right : z.rightUsed = false) :
    let t := load (checked d s z) a b old
    t.reg (reg (slot (arg 4))) = t.reg (reg (port 7)) ↔ z.polarity = d := by
  intro t
  unfold t
  rw [get,get]
  simp +decide [checked,current,putFlags,Store.put,SiteData.flags,left,right,Candidate.openCode]
  cases d <;> cases z.polarity <;> norm_num

end DCH.Unified.Merger.TwoPhaseEngine.Mixed.Sweep
