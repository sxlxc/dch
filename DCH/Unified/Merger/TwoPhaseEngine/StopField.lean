module
public import DCH.Unified.Merger.TwoPhaseEngine.GuardRay
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay CertRefine PerturbCmp FingerTree24Mut
open TieBookWrapper (Heap)
open scoped Classical

variable {s : State} {j : ColumnRay.Shot} {back : Bool} {a b : Word}
  {g h f : Heap} {ids : List ℕ}

def full (j : ColumnRay.Shot) : ColumnRay.Shot := {j with stop := .nil}

theorem sequence (one : Changes ids f g) (two : Changes ids g h) : Changes ids f h := by
  induction two with
  | refl => exact one
  | write _ m old row ih => exact ih.write m ((one.mem _).mp old) row

/-- The inherited endpoint is itself a permissible last test. Temporarily
remove the exclusive stop and put it back from the untouched header field. -/
def setStop (back restore : Bool) : Step R_tp 10 := .seqList [
  .read (high (sitePort back)) (boundField back) (port 1),
  if restore then .read (high (sitePort back)) (outer (!back)) (port 2) else .clear (port 2),
  .write (port 1) 3 (port 2)]

theorem setStop_runs {d : BoundRec} {z : SiteData} {old : Word} {restore : Bool}
    (at_ : bankRegs s (sitePort back) = .ptr j.site.addr)
    (addr : (boundary z back).addr = (j.bound back).addr)
    (hdr : s.heap.lookup j.site.addr = some (siteRow z j.p j.q a b j.work))
    (bd : s.heap.lookup (j.bound back).addr = some (boundRow d old)) :
    let new := if restore then (if back then a else b) else .nil
    ∃ t, ((setStop back restore).toRoutine (port 27)).Runs s t 5 s.size ∧
      saved t = saved s ∧ t.heap = s.heap.insert (j.bound back).addr (boundRow d new) := by
  intro new
  let u := (s.put (port 1) (.ptr (j.bound back).addr)).put (port 2) new
  let t : State := ⟨u.reg,s.heap.insert (j.bound back).addr (boundRow d new)⟩
  have pos : s.reg (high (sitePort back)) = .ptr j.site.addr := at_
  have row : siteRow z j.p j.q a b j.work (boundField back) = .ptr (j.bound back).addr := by
    rw [←addr];cases back <;> rfl
  have keep : siteRow z j.p j.q a b j.work (outer (!back)) = if back then a else b := by
    cases back <;> rfl
  have eq : Function.update (boundRow d old) 3 new = boundRow d new := by
    funext i;fin_cases i <;> rfl
  have exec : (setStop back restore).exec s = some t := by
    cases restore <;>
      simp (disch := first | exact apart _ _ | apply Fusion.ports;decide)
        [Function.update_of_ne (show high (sitePort back) ≠ port 1 from apart _ _),setStop,Step.seqList,Step.exec,pos,hdr,bd,Store.put,row,keep,t,u,new] at eq ⊢ <;> rw [eq]
  refine ⟨t,?_,?_,rfl⟩
  · cases restore <;> exact (Step.sound _ _ exec).1
  funext i
  change u.reg (slot i) = s.reg (slot i)
  simp [u,Store.put,apart]

end DCH.Unified.Merger.TwoPhaseEngine.Wing
